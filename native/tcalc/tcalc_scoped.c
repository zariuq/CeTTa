#include "tcalc_scoped.h"
#include "tcalc_formation.h"
#include "tcalc_term_memo.h"
#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_solver.h"

#include <limits.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

/* The solver of rewrite steps stays with the table, whose terms it reads. */
static void free_solver(void *solver) { tr_ctx_free(solver); }

static tr_ctx *step_solver(TcTerms *terms) {
    if (!terms->solver) {
        terms->solver = tr_ctx_on_fields(terms);
        terms->free_solver = free_solver;
    }
    return terms->solver;
}

static uint64_t bound_index(const TcTerms *terms, TcTerm term) {
    return tc_binder_tag(terms, term) == TC_BINDER_INDEX ? (uint64_t)tc_value(terms, tc_item(terms, term, 1)) : UINT64_MAX;
}

/* A term with some of its parts replaced. Each part is replaced once for each
 * depth, which counts what a replacement needs to know of the binders above. */
typedef struct { TcTerm term; uint32_t depth, next, raise; } EditFrame;
typedef struct TermEdit {
    TcTerms *terms;
    /* What stands for *term: true if it is *term now, or 0 for nothing, and
     * false if it is *term with every item replaced at *depth. Either way it
     * is raised by *raise. */
    bool (*part)(struct TermEdit *, TcTerm *term, uint32_t *depth, uint32_t *raise);
    TcTermMemo done;      /* an expression and the depth of its items */
    EditFrame *frame;     /* the expressions above the part */
    TcTerm *item;         /* their items replaced so far */
    size_t frames, items; /* allocated */
    uint32_t *number;     /* a variable of the solver's frame -> 1 + the caller's unknown */
    uint32_t next;
    const TcTerm *values; /* of the caller's unknowns, 0 for one without */
    uint32_t unknowns;
    TcTerm marker;        /* the head of a text marker */
    TcBinder *binder;
} TermEdit;

static void edit_free(TermEdit *edit) {
    free(edit->done.slots);
    free(edit->frame);
    free(edit->item);
    tc_binder_free(edit->binder);
}

/* Room for one more entry, or false with the table marked as out of memory. */
static bool edit_room(TermEdit *edit, void **entries, size_t *room, size_t used, size_t size) {
    if (used < *room) return true;
    size_t more = *room ? 2 * *room : 64;
    void *grown = more > SIZE_MAX / 2 / size ? NULL : realloc(*entries, more * size);
    if (!grown) { edit->terms->failed = true; return false; }
    *entries = grown;
    *room = more;
    return true;
}

static TcTerm edited(TermEdit *edit, TcTerm term, uint32_t depth) {
    TcTerms *terms = edit->terms;
    size_t height = 0, items = 0;
    for (;;) {
        uint32_t raise = 0;
        if (!edit->part(edit, &term, &depth, &raise)) {
            TcTerm known = tc_memo_get(&edit->done, (uint64_t)depth << 32 | term);
            if (!known) {
                if (!edit_room(edit, (void **)&edit->frame, &edit->frames, height, sizeof(*edit->frame))) return 0;
                edit->frame[height++] = (EditFrame){term, depth, 0, raise};
                term = tc_item(terms, term, 0);
                continue;
            }
            term = known;
        }
        for (;;) {
            if (term && raise && tc_has_binding(terms, term)) {
                if (!edit->binder) edit->binder = tc_binder_new(terms);
                term = edit->binder ? tc_binder_shift(edit->binder, term, raise) : 0;
                if (!term) terms->failed = true;
            }
            if (!term || !height) return term;
            if (!edit_room(edit, (void **)&edit->item, &edit->items, items, sizeof(*edit->item))) return 0;
            edit->item[items++] = term;
            EditFrame *above = &edit->frame[height - 1];
            depth = above->depth;
            uint32_t count = tc_length(terms, above->term);
            if (++above->next < count) { term = tc_item(terms, above->term, above->next); break; }
            items -= count;
            term = tc_expression(terms, edit->item + items, count);
            if (!term || !tc_memo_put(&edit->done, (uint64_t)depth << 32 | above->term, term)) {
                terms->failed = true;
                return 0;
            }
            raise = above->raise;
            --height;
        }
    }
}

/* The value of an unknown, written out, below the binders above the unknown:
 * an index that no binder of the value binds still points where it pointed. */
static bool with_values(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    TcTerms *terms = edit->terms;
    while (!tc_ground(terms, *term)) {
        if (tc_kind(terms, *term) == TC_EXPRESSION) {
            TcBinderTag tag = tc_binder_tag(terms, *term);
            *depth = tag == TC_BINDER_TEXT ? 0 : *depth + (tag == TC_BINDER_LAMBDA);
            return false;
        }
        uint32_t unknown = tc_kind(terms, *term) == TC_UNKNOWN ? tc_index(terms, *term) : UINT32_MAX;
        if (unknown >= edit->unknowns || !edit->values[unknown]) return true;
        *term = edit->values[unknown];
        *raise += *depth;
        *depth = 0;
    }
    return true;
}

TcTerm tc_scoped_instance(TcTerms *terms, TcTerm term, const TcTerm *values, uint32_t unknowns) {
    TermEdit edit = {.terms = terms, .part = with_values, .values = values, .unknowns = unknowns};
    TcTerm answer = values ? edited(&edit, term, 0) : term;
    edit_free(&edit);
    return answer;
}

static bool under_binders(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    TcTerms *terms = edit->terms;
    if (tc_ground(terms, *term)) return true;
    if (tc_kind(terms, *term) == TC_EXPRESSION) {
        *depth += tc_binder_tag(terms, *term) == TC_BINDER_LAMBDA;
        return false;
    }
    if (tc_kind(terms, *term) == TC_LOCAL) {
        uint32_t n = edit->unknowns;
        TcTerm *fields = calloc((size_t)n + 1, sizeof(*fields));
        if (!fields) { terms->failed = true; *term = 0; return true; }
        fields[0] = *term;
        for (uint32_t j = 0; j < n; ++j) {
            TcTerm index = tc_integer(terms, n - j - 1);
            fields[j+1] = index ? tc_binding_form(terms, TC_BINDER_INDEX, &index, 1) : 0;
        }
        *term = terms->failed ? 0 : tc_binding_form(terms, TC_BINDER_APPLY, fields, n + 1);
        free(fields);
        *raise = *depth;
    }
    return true;
}

TcTerm tc_scoped_raise(TcTerms *terms, TcTerm term, uint32_t count) {
    if (!count) return term;
    if (count == UINT32_MAX) return 0;
    TermEdit edit = {.terms = terms, .part = under_binders, .unknowns = count};
    TcTerm answer = edited(&edit, term, 0);
    edit_free(&edit);
    return answer;
}

static TcTerm enclose(TcTerms *terms, TcTerm value, uint32_t n) {
    while (value && n--) value = tc_binding_form(terms, TC_BINDER_LAMBDA, &value, 1);
    return value;
}

/* Rigid binary constructors agree exactly when both fields agree.
 * A continuation slot applied to every enclosing binder in order has
 * the quoted tail as its unique abstraction. A rigid body cannot turn
 * into a drop or an application that admits a shorter choice. */
TcScopeCapture tc_scoped_continuation(TcTerms *t, TcTerm a, TcTerm b) {
    TcScopeCapture none = {0};
    uint32_t depth = 0;
    for (;;) {
        if (tc_length(t, a) != 3 || tc_length(t, b) != 3) return none;
        TcTerm head = tc_item(t, a, 0);
        if (tc_kind(t, head) != TC_SYMBOL || head != tc_item(t, b, 0)) return none;
        TcTerm p = tc_item(t, a, 2), v = tc_item(t, b, 2);
        if (tc_binder_tag(t, v) == TC_BINDER_QUOTE) {
            TcTerm body = tc_item(t, v, 1);
            if (!tc_length(t, body) || tc_kind(t, tc_item(t, body, 0)) != TC_SYMBOL) return none;
            if (depth) {
                if (tc_binder_tag(t, p) != TC_BINDER_APPLY || tc_length(t, p) != depth + 2) return none;
                for (uint32_t j = 0; j < depth; ++j)
                    if (bound_index(t, tc_item(t, p, j + 2)) != depth - 1 - j) return none;
                p = tc_item(t, p, 1);
            }
            if (tc_kind(t, p) != TC_UNKNOWN) return none;
            TcTerm left = enclose(t, tc_item(t, a, 1), depth);
            TcTerm right = enclose(t, tc_item(t, b, 1), depth);
            TcTerm closed = enclose(t, v, depth);
            if (!left || !right || !closed) return none;
            return (TcScopeCapture){p, closed, left, right};
        }
        if (tc_binder_tag(t, p) != TC_BINDER_LAMBDA || tc_binder_tag(t, v) != TC_BINDER_LAMBDA ||
            tc_item(t, a, 1) != tc_item(t, b, 1) || !tc_ground(t, tc_item(t, a, 1))) return none;
        a = tc_item(t, p, 1);
        b = tc_item(t, v, 1);
        ++depth;
    }
}

/* The depth is 0 outside every binder, 1 below one, and in a value copied as text 2 and one more
 * for each binder of that value above the part. */
static bool with_text(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    TcTerms *terms = edit->terms;
    (void)raise;
    for (;;) {
        if (tc_kind(terms, *term) == TC_UNKNOWN && *depth >= 2 && tc_index(terms, *term) >= edit->unknowns) {
            TcTerm text[] = {edit->marker, *term};
            *term = *depth == 2 ? tc_expression(terms, text, 2) : 0;
            return true;
        }
        if (tc_ground(terms, *term) || tc_kind(terms, *term) != TC_EXPRESSION) return true;
        TcBinderTag tag = tc_binder_tag(terms, *term);
        if (tag != TC_BINDER_TEXT || tc_length(terms, *term) != 2) {
            if (tag == TC_BINDER_LAMBDA && *depth != 1) ++*depth;
            return false;
        }
        TcTerm value = tc_item(terms, *term, 1);
        if (*depth >= 2 || (*depth && tc_kind(terms, value) == TC_UNKNOWN && tc_index(terms, value) >= edit->unknowns))
            return true;
        edit->marker = tc_item(terms, *term, 0);
        *term = value;
        *depth *= 2;
    }
}

TcTerm tc_scoped_text(TcTerms *terms, TcTerm term, uint32_t closed) {
    uint8_t flags = tc_node_fast(terms, term)->binder_flags;
    if (!tc_has_binding(terms, term) || (flags & (TC_INFO_KNOWN | TC_INFO_HAS_LOCAL_NAME)) == TC_INFO_KNOWN) return term;
    TermEdit edit = {.terms = terms, .part = with_text, .unknowns = closed};
    term = edited(&edit, term, 0);
    edit_free(&edit);
    return term;
}

static bool applies_unknown(const TcTerms *terms, TcTerm term) {
    return tc_binder_tag(terms, term) == TC_BINDER_APPLY && tc_length(terms, term) > 1 &&
           tc_kind(terms, tc_item(terms, term, 1)) == TC_UNKNOWN;
}

bool tc_scoped_shorter_form(TcTerms *terms, TcTerm value) {
    if (tc_binder_tag(terms, value) != TC_BINDER_LAMBDA) return false;
    while (tc_binder_tag(terms, value) == TC_BINDER_LAMBDA) value = tc_item(terms, value, 1);
    uint32_t count = tc_binder_tag(terms, value) == TC_BINDER_APPLY ? tc_length(terms, value) : 0;
    if (count < 3) return false;
    if (applies_unknown(terms, value)) return true;
    TcTerm last = tc_item(terms, value, count - 1);
    if (bound_index(terms, last) != 0 && !applies_unknown(terms, last)) return false;
    /* A part without x stays itself when a number stands for x. */
    TcBinder *binder = tc_binder_new(terms);
    TcTerm number = tc_integer(terms, 0);
    if (!binder || !number) {
        terms->failed = true;
        tc_binder_free(binder);
        return true;
    }
    bool without = true;
    for (uint32_t i = 1; without && i + 1 < count; ++i) {
        TcTerm part = tc_item(terms, value, i);
        if (!tc_ground(terms, part)) continue;
        TcTerm other = tc_binder_substitute(binder, part, number);
        if (!other) { terms->failed = true; without = true; break; }
        TcTerm shifted = tc_binder_shift(binder, other, 1);
        if (!shifted) { terms->failed = true; without = true; break; }
        without = shifted == part;
    }
    tc_binder_free(binder);
    return without;
}

/* The caller numbers the unknowns of an answer after its own, in the order
 * they appear from left to right. */
static bool renumbered(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    (void)depth; (void)raise;
    if (tc_ground(edit->terms, *term)) return true;
    if (tc_kind(edit->terms, *term) == TC_EXPRESSION) return false;
    uint32_t *number = tc_kind(edit->terms, *term) == TC_LOCAL ? edit->number + tc_index(edit->terms, *term) : NULL;
    if (number && !*number && edit->next < UINT32_MAX) *number = ++edit->next;
    *term = number && *number ? tc_unknown(edit->terms, *number - 1) : 0;
    return true;
}

/* The term with each application a solution may change replaced by its head, as if the head used no
 * argument: an index that has no binder then has none at any value. */
static bool without_arguments(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    TcTerms *terms = edit->terms;
    (void)depth; (void)raise;
    if (tc_ground(terms, *term) || tc_kind(terms, *term) != TC_EXPRESSION) return true;
    if (tc_binder_tag(terms, *term) != TC_BINDER_APPLY || tc_length(terms, *term) < 3) return false;
    TcTerm head = tc_item(terms, *term, 1);
    if (tc_kind(terms, head) != TC_LOCAL && tc_binder_tag(terms, head) != TC_BINDER_TEXT) return false;
    *term = head;
    return true;
}

/* The text of a known term is that term as it stands. */
static bool without_known_text(TermEdit *edit, TcTerm *term, uint32_t *depth, uint32_t *raise) {
    TcTerms *terms = edit->terms;
    (void)depth; (void)raise;
    while (tc_kind(terms, *term) == TC_EXPRESSION && tc_has_binding(terms, *term)) {
        if (tc_binder_tag(terms, *term) != TC_BINDER_TEXT || tc_length(terms, *term) != 2) return false;
        TcKind kind = tc_kind(terms, tc_item(terms, *term, 1));
        if (kind == TC_UNKNOWN || kind == TC_LOCAL) return true;
        *term = tc_item(terms, *term, 1);
    }
    return true;
}

/* One side of a request as the solver reads it. */
static tr_term read_side(TermEdit *edit, tr_ctx *context, TcTerm term) {
    tr_term side = tr_term_of(context, term);
    if (!tr_term_has_text(context, side)) return side;
    edit->part = without_known_text;
    term = edited(edit, term, 0);
    return term ? tr_term_of(context, term) : TR_NONE;
}

/* In a one-way match every occurrence of an unknown determines its value
 * from a fixed subject. The raw body form determines a syntactic body;
 * an application to distinct bound variables determines an abstraction. */
typedef enum { CAPTURE_UNUSED, CAPTURE_TERM, CAPTURE_BODY, CAPTURE_FUNCTION } CaptureKind;
typedef struct { CaptureKind kind; uint32_t extent; } PatternCapture;

typedef struct {
    const TcTerms *terms;
    const tr_ctx *context;
    PatternCapture *captures;
    uint32_t count;
    TcTermMemo seen;   /* term and depth */
    uint64_t *waiting; /* the same */
    size_t waits, room;
    bool no_memory;
} PatternCheck;

static bool matching_capture(PatternCheck *check, TcTerm term, CaptureKind kind, uint32_t extent) {
    if (tc_kind(check->terms, term) != TC_UNKNOWN) return false;
    uint32_t unknown = tc_index(check->terms, term);
    if (unknown >= check->count) return false;
    PatternCapture *old = &check->captures[unknown];
    if (old->kind != CAPTURE_UNUSED) return old->kind == kind && old->extent == extent;
    *old = (PatternCapture){kind, extent};
    return true;
}

/* Looks at a term now, or later where it has parts. Capture constraints only
 * accumulate: revisiting the same vertex at the same depth adds no condition. A
 * different depth needs a fresh check, in particular for raw bodies and loose
 * indices. */
static bool matching_part(PatternCheck *check, TcTerm term, uint32_t depth) {
    if (tc_kind(check->terms, term) == TC_UNKNOWN) return matching_capture(check, term, CAPTURE_TERM, 0);
    if (tc_ground(check->terms, term)) return tr_term_loose(check->context, term) <= depth;
    uint64_t key = (uint64_t)term << 32 | depth;
    if (tc_memo_get(&check->seen, key)) return true;
    if (check->waits == check->room) {
        size_t room = check->room ? 2 * check->room : 64;
        uint64_t *waiting = room > SIZE_MAX / 2 / sizeof(*waiting) ? NULL : realloc(check->waiting, room * sizeof(*waiting));
        if (!waiting) { check->no_memory = true; return false; }
        check->waiting = waiting;
        check->room = room;
    }
    check->waiting[check->waits++] = key;
    if (!tc_memo_put(&check->seen, key, term)) check->no_memory = true;
    return !check->no_memory;
}

static bool matching_pattern(PatternCheck *check, TcTerm pattern) {
    const TcTerms *terms = check->terms;
    bool matches = matching_part(check, pattern, 0);
    while (matches && check->waits) {
        uint64_t key = check->waiting[--check->waits];
        TcTerm term = (TcTerm)(key >> 32);
        uint32_t depth = (uint32_t)key, count = tc_length(terms, term);
        switch (tc_binder_tag(terms, term)) {
        case TC_BINDER_LAMBDA:
            matches = depth < UINT32_MAX && matching_part(check, tc_item(terms, term, 1), depth + 1);
            break;
        case TC_BINDER_TEXT:
            matches = depth && matching_capture(check, tc_item(terms, term, 1), CAPTURE_BODY, depth);
            break;
        case TC_BINDER_APPLY:
            matches = count > 2 && matching_capture(check, tc_item(terms, term, 1), CAPTURE_FUNCTION, count - 2);
            for (uint32_t i = 2; matches && i < count; ++i) {
                matches = bound_index(terms, tc_item(terms, term, i)) < depth;
                for (uint32_t j = 2; matches && j < i; ++j)
                    matches = tc_item(terms, term, j) != tc_item(terms, term, i);
            }
            break;
        default:
            for (uint32_t i = 0; matches && i < count; ++i) matches = matching_part(check, tc_item(terms, term, i), depth);
        }
    }
    return matches;
}

bool tc_native_pattern_enabled(void) {
    static _Atomic int allow = -1;
    int v = atomic_load_explicit(&allow, memory_order_relaxed);
    if (v < 0) {
        const char *backend = getenv("TCALC_REF_BACKEND");
        v = (!backend || !*backend || !strcmp(backend, "c")) ? 1 : 0;
        atomic_store_explicit(&allow, v, memory_order_relaxed);
    }
    return v != 0;
}

/* Substitution can expose an inverse pair even below a binder. Compute
 * applications before comparing heads, so the rebuilt terms see the same
 * constructor equations as products. An open application keeps its spine.
 * Spend from the original question's allowance, including on refusal. */
static TcScopedVerdict comparison_sides(TcTerms *terms, TcTerm *left, TcTerm *right, uint64_t *fuel) {
    if (!terms->quote_head && !terms->drop_head && !terms->clause_patterns) return TC_SCOPED_ADMITTED;
    TcTerm *sides[] = {left, right};
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < 2; ++i) {
        TcTerm term = *sides[i];
        if (!tc_has_binding(terms, term) ||
            (tc_node_fast(terms, term)->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) == TC_INFO_KNOWN)
            continue;
        if (!binder && !(binder = tc_binder_new(terms))) return TC_SCOPED_NO_MEMORY;
        status = tc_binder_compute(binder, term, fuel, sides[i]);
        if (status != TC_DECIDED_ADMITTED) break;
    }
    tc_binder_free(binder);
    if (status == TC_DECIDED_NO_MEMORY || terms->failed) return TC_SCOPED_NO_MEMORY;
    if (status == TC_DECIDED_INTERRUPTED || !*fuel) return TC_SCOPED_EXHAUSTED;
    if (status != TC_DECIDED_ADMITTED) return TC_SCOPED_UNDECIDED;
    if (tc_flexible_patterns(terms) && !tc_align_patterns(terms, left, right)) return TC_SCOPED_NO_MEMORY;
    return TC_SCOPED_ADMITTED;
}

/* This request has one equation in a fresh frame, read by fields.
 * A tuple with a different symbol in its first field cannot be
 * matched by instantiating the other fields. Preserve the fuel cut:
 * the free solver visits the tuple, then its fields right-to-left.
 * A ground pair or a bare local against ground needs at most one
 * visit. More deeply open terms keep the general decision. */
static bool field_clash(const TcTerms *terms, tr_term a, tr_term b, uint64_t fuel) {
    if (a == b || !tc_ground(terms, b) || tc_has_binding(terms, a) ||
        tc_has_binding(terms, b) || tc_kind(terms, a) != TC_EXPRESSION ||
        tc_kind(terms, b) != TC_EXPRESSION) return false;
    const TcNode *l = tc_node_fast(terms, a), *r = tc_node_fast(terms, b);
    if ((l->ground | r->ground) & TC_NODE_NUMBER) return false;
    uint32_t n = l->length;
    if (n != r->length) return true;
    if (!n || fuel <= n) return false;
    TcTerm x = tc_item(terms, a, 0), y = tc_item(terms, b, 0);
    if (x == y || tc_kind(terms, x) != TC_SYMBOL || tc_kind(terms, y) != TC_SYMBOL) return false;
    for (uint32_t j = 1; j < n; ++j) {
        TcTerm u = tc_item(terms, a, j);
        if (!tc_ground(terms, u) && tc_kind(terms, u) != TC_UNKNOWN) return false;
    }
    return true;
}

TcScopedVerdict tc_scoped_request(TcTerms *terms, TcScopedRequest request,
                                  TcTerm left, TcTerm right, uint32_t unknowns,
                                  TcTerm *values, uint32_t *total, uint64_t *fuel) {
    if (!*fuel) return TC_SCOPED_EXHAUSTED;
    if (unknowns >= INT32_MAX) return TC_SCOPED_UNDECIDED;
    bool solve = request == TC_SCOPED_SOLVE, normalize = request == TC_SCOPED_NORMALIZE || request == TC_SCOPED_MAKE;
    if (!normalize && left && right) {
        TcScopedVerdict aligned = comparison_sides(terms, &left, &right, fuel);
        if (aligned != TC_SCOPED_ADMITTED) return aligned;
    }
    if (solve && unknowns && right && left && tc_has_binding(terms, left)) {
        /* Respect explicit comparison and strict kernel requests. */
        if (tc_native_pattern_enabled() &&
            tc_binder_solve_pattern(terms, left, right, unknowns, values, fuel)) {
            *total = unknowns;
            return TC_SCOPED_ADMITTED;
        }
    }
    if (terms->failed) return TC_SCOPED_NO_MEMORY;
    tr_ctx *context = step_solver(terms);
    if (!context) return TC_SCOPED_UNDECIDED;
    TermEdit edit = {.terms = terms, .next = unknowns};
    tr_term small[8] = {0};
    tr_term *instances = unknowns <= 8 ? small : calloc(unknowns, sizeof(*instances));
    tr_state *frame = NULL;
    TcScopedVerdict answer = TC_SCOPED_NO_MEMORY;
    if (!instances) goto done;
    answer = TC_SCOPED_UNDECIDED;
    tr_term a = read_side(&edit, context, left), b = right ? read_side(&edit, context, right) : TR_NONE;
    if (!a || (right && !b) || tr_term_has_var(context, a) || tr_term_has_var(context, b)) goto done;
    if (solve && b && field_clash(terms, a, b, *fuel)) {
        const char *backend = getenv("TCALC_REF_BACKEND");
        if (!backend || !*backend || !strcmp(backend, "c")) {
            answer = TC_SCOPED_REFUSED;
            goto done;
        }
    }
    tr_eq equation = {a, b};
    tr_guard guard = {.kind = request == TC_SCOPED_EQUAL ? TR_G_EQUAL : TR_G_DIFFERENT, .a = a, .b = b};
    tr_make make = {.label = a};
    tr_firing firing = {.locals = unknowns}, named = {.fresh = tr_term_names(context, a)};
    if (tr_term_names(context, b) > named.fresh) named.fresh = tr_term_names(context, b);
    if (solve) { firing.tells = &equation; firing.ntells = 1; }
    else if (normalize) { firing.makes = &make; firing.nmakes = 1; }
    else { firing.guards = &guard; firing.nguards = 1; }
    bool raw_match = false;
    if (solve && unknowns && tr_term_has_text(context, a) && tc_ground(terms, b) && !tr_term_loose(context, b)) {
        PatternCheck check = {.terms = terms, .context = context, .count = unknowns};
        check.captures = calloc(unknowns, sizeof(*check.captures));
        check.no_memory = !check.captures;
        raw_match = check.captures && matching_pattern(&check, a);
        free(check.captures);
        free(check.waiting);
        free(check.seen.slots);
        if (check.no_memory) { answer = TC_SCOPED_NO_MEMORY; goto done; }
    }
    tr_firing_ext semantics = {.has_budget = true, .budget = *fuel, .general = solve && !raw_match};
    tr_occ made = 0;
    tr_result result = {.locals = solve || normalize ? instances : NULL, .made = normalize ? &made : NULL};
    frame = tr_state_new(context);
    if (named.fresh && tr_fire(frame, &named, NULL) != TR_ADMITTED) goto done;
    tr_verdict verdict = solve || normalize ? tr_fire_ext(frame, &firing, &semantics, &result)
                                            : tr_admits_ext(frame, &firing, &semantics, &result);
    *fuel = tr_state_last_fuel_remaining(frame);
    if (verdict != TR_ADMITTED) {
        answer = verdict == TR_REFUSED ? TC_SCOPED_REFUSED :
                 verdict == TR_BUDGET_EXHAUSTED ? TC_SCOPED_EXHAUSTED : TC_SCOPED_UNDECIDED;
        goto done;
    }
    if (solve || normalize) {
        TcTerm normal = 0;
        if (normalize) {
            if (!tr_present(frame, made, &normal)) goto done;
            if (tr_term_loose(context, normal)) {
                free(edit.done.slots);
                edit.done = (TcTermMemo){0};
                edit.part = without_arguments;
                if (request == TC_SCOPED_MAKE) normal = edited(&edit, normal, 0);
                if (normal && tr_term_loose(context, tr_term_of(context, normal))) answer = TC_SCOPED_REFUSED;
                goto done;
            }
        }
        uint32_t count = solve ? unknowns : 1;
        const TcTerm *answers = solve ? instances : &normal;
        bool open = false;
        for (uint32_t i = 0; i < count; ++i) {
            if (tr_term_has_text(context, answers[i])) goto done;
            open |= !tc_ground(terms, answers[i]);
        }
        if (open) {
            size_t variables = tr_vars(frame);
            if (!(edit.number = calloc(variables ? variables : 1, sizeof(*edit.number)))) {
                answer = TC_SCOPED_NO_MEMORY;
                goto done;
            }
            /* Aliased old unknowns retain one of their original identities. */
            for (uint32_t i = unknowns; i > 0; --i)
                if (tr_term_kind(context, instances[i - 1]) == TR_VAR)
                    edit.number[tr_term_index(context, instances[i - 1])] = i;
            free(edit.done.slots);
            edit.done = (TcTermMemo){0};
            edit.part = renumbered;
        }
        for (uint32_t i = 0; i < count; ++i)
            if (!(values[i] = open ? edited(&edit, answers[i], 0) : answers[i])) goto done;
        *total = edit.next;
    }
    answer = TC_SCOPED_ADMITTED;
done:
    if (terms->failed) answer = TC_SCOPED_NO_MEMORY;
    if (frame) tr_state_free(frame);
    if (instances != small) free(instances);
    edit_free(&edit);
    free(edit.number);
    return answer;
}
