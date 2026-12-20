#include "tcalc_scoped.h"
#include "tcalc_formation.h"
#include "tcalc_term_memo.h"
#include "tcalc_binder.h"
#include "tcalc_records.h"
#include "tcalc_ref.h"
#include "tcalc_premises.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* The canonical solver reads a term view. Occurrences, commit and the
 * caller's substitution remain with the host. A tuple includes its head as
 * a field, so the view also preserves variable heads and scalar atoms. */
typedef struct {
    TcTerms *terms;
    tr_ctx *context;
    tr_term *projected; /* dense cache for projections shared across calls */
    TcTermMemo reached; /* single request, keyed by node in this fixed context */
    TcTerm *decoded;
    uint32_t *variables;
    uint32_t next;
    bool normalizing;
    bool has_text;
    bool authored;
    bool proof_operand;
    bool pattern;
    bool no_memory;
} TermView;

static tr_term project_term(TermView *view, TcTerm term);

static char *project_name(const TcTerms *terms, TcTerm term) {
    size_t length;
    const char *bytes = tc_bytes(terms, term, &length);
    if (memchr(bytes, 0, length)) return NULL;
    char *name = malloc(length + 1);
    if (name) { memcpy(name, bytes, length); name[length] = 0; }
    return name;
}

static tr_term project_application(TermView *view, TcTerm term, uint32_t skip, const char *symbol) {
    uint32_t count = tc_length(view->terms, term) - skip;
    tr_term small[8];
    tr_term *items = count <= 8 ? small : calloc(count, sizeof(*items));
    if (!items) { view->no_memory = true; return TR_NONE; }
    bool complete = true;
    for (uint32_t i = 0; i < count; ++i) {
        items[i] = project_term(view, tc_item(view->terms, term, i + skip));
        if (!items[i]) { complete = false; break; }
    }
    tr_term answer = complete ? tr_app(view->context, tr_symbol(view->context, symbol, count), items) : TR_NONE;
    if (items != small) free(items);
    return answer;
}

static tr_term project_term(TermView *view, TcTerm term) {
    tr_term saved = view->projected ? view->projected[term] : tc_memo_get(&view->reached, term);
    if (saved) return saved;
    TcTerms *terms = view->terms;
    tr_ctx *context = view->context;
    tr_term answer = TR_NONE;
    size_t length;
    const char *bytes;
    switch (tc_kind(terms, term)) {
    case TC_SYMBOL:
        if (view->authored) {
            char *name = project_name(terms, term);
            if (name) { answer = tr_const(context, name); free(name); }
        } else {
            bytes = tc_bytes(terms, term, &length);
            answer = tr_string(context, bytes, length);
            answer = tr_app(context, tr_symbol(context, "symbol", 1), &answer);
        }
        break;
    case TC_STRING:
        bytes = tc_bytes(terms, term, &length);
        answer = tr_string(context, bytes, length);
        break;
    case TC_INTEGER:
        answer = tr_code(context, tc_value(terms, term));
        break;
    case TC_BIG_INTEGER:
        bytes = tc_bytes(terms, term, &length);
        answer = tr_number(context, bytes, length);
        break;
    case TC_UNKNOWN:
        answer = tr_local(context, tc_index(terms, term));
        break;
    case TC_LOCAL:
        if (view->authored) answer = tr_local(context, tc_index(terms, term));
        break;
    case TC_EXPRESSION: {
        unsigned count = tc_length(terms, term);
        TcTerm head = count ? tc_item(terms, term, 0) : 0;
        if (!head || tc_kind(terms, head) != TC_BINDING) {
            /* A zero-argument solver symbol denotes an atom. Preserve
             * the tuple for proof operands and scalar literals. Otherwise
             * (1.5) would acquire the value 1.5 before formation. */
            if (view->authored && head && tc_kind(terms, head) == TC_SYMBOL &&
                (count > 1 || (!view->proof_operand && !tc_literal_class(terms, head)))) {
                char *name = project_name(terms, head);
                if (name) { answer = project_application(view, term, 1, name); free(name); }
            } else {
                answer = project_application(view, term, 0, view->authored ? "," : "tuple");
            }
            break;
        }
        TcTerm argument = count > 1 ? tc_item(terms, term, 1) : 0;
        switch ((TcBinderTag)tc_value(terms, head)) {
        case TC_BINDER_LAMBDA: {
            tr_term body = project_term(view, argument);
            if (body) answer = tr_lam(context, body);
            break;
        }
        case TC_BINDER_INDEX:
            answer = tr_bvar(context, (uint64_t)tc_value(terms, argument));
            break;
        case TC_BINDER_APPLY:
            answer = project_application(view, term, 1, "@apply");
            break;
        case TC_BINDER_TEXT: {
            view->has_text = true;
            tr_term body = project_term(view, argument);
            if (body)
                answer = view->normalizing && tc_ground(terms, argument) ? body : tr_text(context, body);
            break;
        }
        case TC_BINDER_NAME:
            answer = tr_name(context, tc_index(terms, argument));
            break;
        case TC_BINDER_BUILD_FRESH:
            if (view->authored) answer = tr_fresh(context, tc_index(terms, argument));
            break;
        default:
            break;
        }
        break;
    }
    case TC_BINDING:
        break;
    }
    if (view->projected) view->projected[term] = answer;
    else if (answer) {
        size_t used = view->reached.used;
        tc_memo_put(&view->reached, term, answer);
        if (view->reached.used == used) {
            view->no_memory = true;
            return TR_NONE;
        }
    }
    return answer;
}

tr_term tc_scoped_project(TcTerms *terms, tr_ctx *context, TcTerm term,
                          TcScopedProjection *projection) {
    if (!terms || !context || !projection || !term || term >= terms->nodes ||
        terms->node[term].kind == TC_RECYCLED_NODE) return TR_NONE;
    if (!projection->items) {
        projection->items = calloc(terms->nodes, sizeof(*projection->items));
        if (!projection->items) return TR_NONE;
        projection->capacity = terms->nodes;
        projection->terms = terms;
        projection->context = context;
        projection->collections = terms->collections;
    }
    if (projection->terms != terms || projection->context != context) return TR_NONE;
    if (projection->collections != terms->collections) {
        memset(projection->items, 0, projection->capacity * sizeof(*projection->items));
        projection->collections = terms->collections;
    }
    if (projection->capacity < terms->nodes) {
        size_t capacity = terms->nodes;
        if (projection->capacity <= SIZE_MAX / 2 && capacity < 2 * projection->capacity)
            capacity = 2 * projection->capacity;
        if (capacity > SIZE_MAX / sizeof(*projection->items)) return TR_NONE;
        tr_term *items = realloc(projection->items, capacity * sizeof(*items));
        if (!items) return TR_NONE;
        memset(items + projection->capacity, 0, (capacity - projection->capacity) * sizeof(*items));
        projection->items = items;
        projection->capacity = capacity;
    }
    TermView view = {.terms = terms, .context = context, .authored = true, .projected = projection->items};
    return project_term(&view, term);
}

tr_term tc_scoped_operand(TcTerms *terms, tr_ctx *context, TcTerm term) {
    if (!terms || !context || !term || term >= terms->nodes ||
        terms->node[term].kind == TC_RECYCLED_NODE) return TR_NONE;
    TermView view = {.terms = terms, .context = context, .authored = true, .proof_operand = true};
    tr_term result = project_term(&view, term);
    free(view.reached.slots);
    return result;
}

tr_term tc_scoped_template(TcTerms *terms, tr_ctx *context, TcTerm term) {
    TcScopedProjection projection = {0};
    tr_term result = tc_scoped_project(terms, context, term, &projection);
    free(projection.items);
    return result;
}

static TcTerm decode_term(TermView *view, tr_term term) {
    if (!term) return 0;
    if (view->decoded[term]) return view->decoded[term];
    TcTerms *terms = view->terms;
    tr_ctx *context = view->context;
    TcTerm answer = 0;
    size_t length;
    const char *bytes;
    switch (tr_term_kind(context, term)) {
    case TR_LOCAL:
        if (view->pattern) answer = tc_local(terms, tr_term_index(context, term));
        break;
    case TR_FRESH:
        if (view->pattern) {
            TcTerm slot = tc_integer(terms, tr_term_index(context, term));
            if (slot) answer = tc_binding_form(terms, TC_BINDER_BUILD_FRESH, &slot, 1);
        }
        break;
    case TR_VAR: {
        if (!view->variables) break;
        uint32_t i = tr_term_index(context, term);
        if (!view->variables[i]) {
            if (view->next == UINT32_MAX) return 0;
            view->variables[i] = ++view->next;
        }
        answer = tc_unknown(terms, view->variables[i] - 1);
        break;
    }
    case TR_CODE:
        answer = tc_integer(terms, tr_term_code(context, term));
        break;
    case TR_BIGNAT:
        bytes = tr_term_bignum(context, term, &length);
        answer = tc_number(terms, bytes, length);
        break;
    case TR_STRING:
        bytes = tr_term_string(context, term, &length);
        answer = tc_string(terms, bytes, length);
        break;
    case TR_LAM: {
        TcTerm body = decode_term(view, tr_term_arg(context, term, 0));
        if (body) answer = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
        break;
    }
    case TR_BVAR:
    case TR_NAME: {
        bool bound = tr_term_kind(context, term) == TR_BVAR;
        uint64_t index = bound ? tr_bvar_index(context, term) : tr_term_index(context, term);
        TcTerm number = tc_integer(terms, (int64_t)index);
        if (number) answer = tc_binding_form(terms, bound ? TC_BINDER_INDEX : TC_BINDER_NAME, &number, 1);
        break;
    }
    case TR_APP: {
        const char *head = tr_symbol_name(context, tr_term_symbol(context, term));
        uint32_t count = tr_term_arity(context, term);
        if (!view->authored && !strcmp(head, "symbol") && count == 1) {
            tr_term name = tr_term_arg(context, term, 0);
            bytes = tr_term_string(context, name, &length);
            answer = tc_symbol(terms, bytes, length);
            break;
        }
        bool apply = !strcmp(head, "@apply");
        bool named = view->authored && !apply && strcmp(head, ",");
        if (!view->authored && !apply && strcmp(head, "tuple")) break;
        if (named && !count) { answer = tc_symbol(terms, head, strlen(head)); break; }
        if (named && count == UINT32_MAX) break;
        uint32_t width = count + named;
        TcTerm small[8];
        TcTerm *items = width <= 8 ? small : calloc(width, sizeof(*items));
        if (!items) { view->no_memory = true; break; }
        bool complete = !named || (items[0] = tc_symbol(terms, head, strlen(head))) != 0;
        for (uint32_t i = 0; complete && i < count; ++i)
            complete = (items[i + named] = decode_term(view, tr_term_arg(context, term, i))) != 0;
        if (complete) answer = apply ? tc_binding_form(terms, TC_BINDER_APPLY, items, width)
                                     : tc_expression(terms, items, width);
        if (items != small) free(items);
        break;
    }
    default:
        break;
    }
    view->decoded[term] = answer;
    return answer;
}

TcTerm tc_scoped_syntax(TcTerms *terms, tr_ctx *context, tr_term term, TcTerm *cache, size_t count) {
    if (!term || term >= count || term > tr_ctx_terms(context)) return 0;
    TermView view = {.terms = terms, .context = context, .authored = true, .pattern = true, .decoded = cache};
    return decode_term(&view, term);
}

TcTerm tc_scoped_value(TcTerms *terms, tr_ctx *context, tr_term term) {
    uint32_t names;
    if (!tr_term_closed_scope(context, term, &names)) return 0;
    TermView view = {.terms = terms, .context = context, .authored = true};
    view.decoded = calloc(tr_ctx_terms(context) + 1, sizeof(*view.decoded));
    if (!view.decoded) return 0;
    TcTerm result = decode_term(&view, term);
    free(view.decoded);
    return result;
}

TcTerm tc_scoped_table_value(TcTerms *terms, tr_ctx *context, tr_term root) {
    uint32_t names;
    if (!tr_term_closed_scope(context, root, &names) || names) return 0;
    TermView view = {.terms = terms, .context = context, .authored = true};
    view.decoded = calloc((size_t)root + 1, sizeof(*view.decoded));
    if (!view.decoded) return 0;
    for (size_t i = 1; i <= root; ++i) {
        tr_term entry = (tr_term)i;
        if (tr_term_kind(context, entry) == TR_VAR || !decode_term(&view, entry)) break;
    }
    TcTerm result = view.decoded[root];
    free(view.decoded);
    return result;
}

TcTerm tc_scoped_abstract(TcTerms *terms, TcTerm name, TcTerm body) {
    TermView view = {.terms = terms, .context = tr_ctx_new()};
    if (!view.context) return 0;
    TcTerm result = 0;
    tr_term variable = project_term(&view, name);
    tr_term value = project_term(&view, body);
    tr_term abstraction = variable && value ? tc_abstract_of(view.context, variable, value) : TR_NONE;
    if (abstraction) {
        view.decoded = calloc(tr_ctx_terms(view.context) + 1, sizeof(*view.decoded));
        if (view.decoded) result = decode_term(&view, abstraction);
    }
    free(view.reached.slots);
    free(view.decoded);
    tr_ctx_free(view.context);
    return result;
}

/* In a one-way match every occurrence of an unknown determines its value
 * from a fixed subject. The raw body form determines a syntactic body;
 * an application to distinct bound variables determines an abstraction. */
typedef enum { CAPTURE_UNUSED, CAPTURE_TERM, CAPTURE_BODY, CAPTURE_FUNCTION } CaptureKind;
typedef struct { CaptureKind kind; uint32_t extent; } PatternCapture;

typedef struct {
    const tr_ctx *context;
    PatternCapture *captures;
    uint32_t count;
    uint32_t *seen;
} PatternCheck;

static bool matching_capture(PatternCheck *check, tr_term term, CaptureKind kind, uint32_t extent) {
    if (tr_term_kind(check->context, term) != TR_LOCAL) return false;
    uint32_t local = tr_term_index(check->context, term);
    if (local >= check->count) return false;
    PatternCapture *old = &check->captures[local];
    if (old->kind != CAPTURE_UNUSED) return old->kind == kind && old->extent == extent;
    *old = (PatternCapture){kind, extent};
    return true;
}

static bool matching_pattern(PatternCheck *check, tr_term term, uint32_t depth) {
    const tr_ctx *context = check->context;
    /* Capture constraints only accumulate. Revisiting the same vertex
     * at the same depth adds no condition. A different depth needs a
     * fresh check, in particular for raw bodies and loose indices. */
    if (depth == UINT32_MAX) return false;
    if (check->seen[term] == depth + 1) return true;
    check->seen[term] = depth + 1;
    tr_kind kind = tr_term_kind(context, term);
    if (kind == TR_BVAR) return tr_bvar_index(context, term) < depth;
    if (kind == TR_LAM) return matching_pattern(check, tr_term_arg(context, term, 0), depth + 1);
    if (kind == TR_LOCAL) return matching_capture(check, term, CAPTURE_TERM, 0);
    if (kind != TR_APP) return true;
    uint32_t count = tr_term_arity(context, term);
    const char *head = tr_symbol_name(context, tr_term_symbol(context, term));
    if (!strcmp(head, "@text")) {
        return depth && count == 1 && matching_capture(check, tr_term_arg(context, term, 0), CAPTURE_BODY, depth);
    }
    if (!strcmp(head, "@apply")) {
        if (count < 2 || !matching_capture(check, tr_term_arg(context, term, 0), CAPTURE_FUNCTION, count - 1))
            return false;
        for (uint32_t i = 1; i < count; ++i) {
            tr_term arg = tr_term_arg(context, term, i);
            if (tr_term_kind(context, arg) != TR_BVAR || tr_bvar_index(context, arg) >= depth) return false;
            for (uint32_t j = 1; j < i; ++j)
                if (tr_term_arg(context, term, j) == arg) return false;
        }
        return true;
    }
    for (uint32_t i = 0; i < count; ++i)
        if (!matching_pattern(check, tr_term_arg(context, term, i), depth)) return false;
    return true;
}

TcScopedVerdict tc_scoped_request(TcTerms *terms, TcScopedRequest request,
                                  TcTerm left, TcTerm right, uint32_t unknowns,
                                  TcTerm *values, uint32_t *total, uint64_t *fuel) {
    if (!*fuel) return TC_SCOPED_EXHAUSTED;
    if (unknowns >= INT32_MAX) return TC_SCOPED_UNDECIDED;
    bool solve = request == TC_SCOPED_SOLVE, normalize = request == TC_SCOPED_NORMALIZE;
    if (solve && unknowns && right && left && tc_has_binding(terms, left)) {
        /* Respect explicit comparison and strict kernel requests. */
        const char *backend = getenv("TCALC_REF_BACKEND");
        if ((!backend || !*backend || !strcmp(backend, "c")) &&
            tc_binder_solve_pattern(terms, left, right, unknowns, values, fuel)) {
            *total = unknowns;
            return TC_SCOPED_ADMITTED;
        }
    }
    size_t count = unknowns ? unknowns : 1;
    tr_term *instances = solve || normalize ? calloc(count, sizeof(*instances)) : NULL;
    TermView view = {.terms = terms, .context = tr_ctx_new(), .next = unknowns, .normalizing = normalize};
    TcScopedVerdict answer = TC_SCOPED_NO_MEMORY;
    tr_state *frame = NULL;
    if (!view.context || ((solve || normalize) && !instances)) goto done;
    tr_term a = project_term(&view, left);
    bool raw_body = view.has_text;
    tr_term b = right ? project_term(&view, right) : TR_NONE;
    if (!a || (right && !b)) {
        if (!view.no_memory) answer = TC_SCOPED_UNDECIDED;
        goto done;
    }
    tr_eq equation = {a, b};
    tr_guard guard = {.kind = request == TC_SCOPED_EQUAL ? TR_G_EQUAL : TR_G_DIFFERENT, .a = a, .b = b};
    tr_make make = {.label = a};
    tr_firing firing = {.locals = unknowns};
    if (solve) { firing.tells = &equation; firing.ntells = 1; }
    else if (normalize) { firing.makes = &make; firing.nmakes = 1; }
    else { firing.guards = &guard; firing.nguards = 1; }
    bool raw_match = false;
    if (raw_body && solve && unknowns && tc_ground(terms, right) && !tr_term_loose(view.context, b)) {
        PatternCapture small[16] = {0};
        PatternCapture *captures = unknowns <= 16 ? small : calloc(unknowns, sizeof(*captures));
        uint32_t *seen = calloc((size_t)a + 1, sizeof(*seen));
        if (!captures || !seen) {
            if (captures != small) free(captures);
            free(seen);
            goto done;
        }
        PatternCheck check = {.context = view.context, .captures = captures, .count = unknowns, .seen = seen};
        raw_match = matching_pattern(&check, a, 0);
        if (captures != small) free(captures);
        free(seen);
    }
    tr_firing_ext semantics = {.has_budget = true, .budget = *fuel, .general = solve && !raw_match};
    tr_occ made = 0;
    tr_result result = {.locals = instances, .made = normalize ? &made : NULL};
    frame = tr_state_new(view.context);
    tr_verdict verdict = solve || normalize ? tr_fire_ext(frame, &firing, &semantics, &result)
                                            : tr_admits_ext(frame, &firing, &semantics, &result);
    *fuel = tr_state_last_fuel_remaining(frame);
    if (verdict != TR_ADMITTED) {
        answer = verdict == TR_REFUSED ? TC_SCOPED_REFUSED :
                 verdict == TR_BUDGET_EXHAUSTED ? TC_SCOPED_EXHAUSTED : TC_SCOPED_UNDECIDED;
        goto done;
    }
    if (solve || normalize) {
        size_t variables = tr_vars(frame);
        view.variables = calloc(variables ? variables : 1, sizeof(*view.variables));
        view.decoded = calloc(tr_ctx_terms(view.context) + 1, sizeof(*view.decoded));
        if (!view.variables || !view.decoded) goto done;
        answer = TC_SCOPED_UNDECIDED;
        /* Aliased old unknowns retain one of their original identities. */
        for (uint32_t i = unknowns; i > 0; --i)
            if (tr_term_kind(view.context, instances[i - 1]) == TR_VAR)
                view.variables[tr_term_index(view.context, instances[i - 1])] = i;
        if (solve) {
            for (uint32_t i = 0; i < unknowns; ++i)
                if (!(values[i] = decode_term(&view, instances[i]))) goto done;
        } else {
            tr_term value;
            if (!tr_present(frame, made, &value)) goto done;
            if (tr_term_loose(view.context, value)) { answer = TC_SCOPED_REFUSED; goto done; }
            if (!(values[0] = decode_term(&view, value))) goto done;
        }
        *total = view.next;
    }
    answer = TC_SCOPED_ADMITTED;
done:
    if (view.no_memory || terms->failed) answer = TC_SCOPED_NO_MEMORY;
    if (frame) tr_state_free(frame);
    tr_ctx_free(view.context);
    free(view.variables);
    free(view.decoded);
    free(view.reached.slots);
    free(instances);
    return answer;
}
