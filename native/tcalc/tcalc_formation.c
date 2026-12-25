#define _POSIX_C_SOURCE 200809L
#include "tcalc_formation.h"
#include "../../src/utf8.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_lists.generated.h"
#include "tcalc_term_facts.h"
#include "tcalc_term_memo.h"

#include <locale.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t arity(const TcTerms *terms, TcTerm term) {
    return term && tc_kind(terms, term) == TC_EXPRESSION ? tc_length(terms, term) : 0;
}

static bool head_is(const TcTerms *terms, TcTerm value, const char *name) {
    TcTerm head = tc_item(terms, value, 0);
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t n;
    const char *bytes = tc_bytes(terms, head, &n);
    return n == strlen(name) && !memcmp(bytes, name, n);
}

const TcContextPort *tc_port(const ProgramView *program, TcTerm head, uint32_t port, bool equational) {
    const TcContextPort *all = NULL;
    for (size_t i = 0; i < program->ports; ++i) {
        const TcContextPort *field = &program->port[i];
        if (field->head != head || field->equational != equational) continue;
        if (field->port == port) return field;
        if (field->port == UINT32_MAX) all = field;
    }
    return all;
}

static TcTerm free_sort(const TcTerms *terms, TcTerm value, TcTerm head) {
    if (arity(terms, value) != 2 || arity(terms, head) != 2 || !head_is(terms, head, "Free")) return 0;
    TcKind name = tc_kind(terms, tc_item(terms, value, 1));
    return name == TC_SYMBOL || name == TC_STRING ? tc_item(terms, head, 1) : 0;
}

TcTerm tc_free_name(const TcTerms *terms, TcTerm value) {
    TcTerm head = arity(terms, value) ? tc_item(terms, value, 0) : 0;
    return free_sort(terms, value, head) ? tc_item(terms, value, 1) : 0;
}

/* A parameter of a schematic question stands for any value. A free name
 * of a collection sort does so in every question: nothing tells which
 * members it has, or how many. */
bool tc_unknown_value(const TcTerms *terms, const ProgramView *program, TcTerm value) {
    while (tc_binder_tag(terms, value) == TC_BINDER_APPLY && arity(terms, value) > 1) value = tc_item(terms, value, 1);
    TcTerm name = tc_free_name(terms, value);
    if (!name) return false;
    TcTerm parameters = program->proof_assumptions ? tc_item(terms, program->proof_assumptions, 0) : 0;
    if (!tc_form_head(terms, parameters, "parameters")) parameters = 0;
    for (uint32_t i = 1; i < tc_length(terms, parameters); ++i)
        if (tc_item(terms, parameters, i) == name) return true;
    TcTerm sort = tc_item(terms, tc_item(terms, value, 0), 1);
    while (arity(terms, sort) == 3 && head_is(terms, sort, "Arrow")) sort = tc_item(terms, sort, 2);
    return tc_builtin_collection_kind(terms, sort) != TC_NOT_COLLECTION;
}

/* A question's free atoms are typed constants of its local signature.
 * The proof and search suggestions are never a source of constants.
 * Visit shared subterms once and keep each sort with its name. Only
 * enumeration requests literal hints. A hint never extends a scope. */
TcDecision tc_question_atoms(TcTerms *terms, const ProgramView *program, unsigned literals,
                             TcTerm *values, uint64_t *remaining) {
    TcTerm *stack = NULL, *items = NULL;
    size_t size = 0, cap = 0, count = 0, available = 0;
    TcTermMemo seen = {0};
    TcDecision status = TC_DECIDED_NO_MEMORY;
    const TcTerm roots[] = {program->proof_assumptions, program->question_output, program->question_input};
    *values = 0;
    /* A declaration may itself mention a literal name. Keep the
     * declaration's sort with it, just as for a name in the question. */
    for (size_t i = 0; i < program->terms; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm p = program->term[i];
        if (p && (literals || tc_kind(terms, p) == TC_EXPRESSION) &&
            !tc_push_u32(realloc, &stack, &size, &cap, p)) goto done;
    }
    for (size_t i = 0; i < program->relations; ++i)
        if (!tc_push_u32(realloc, &stack, &size, &cap, program->relation[i])) goto done;
    for (size_t i = 0; i < sizeof roots / sizeof *roots; ++i)
        if (roots[i] && !tc_push_u32(realloc, &stack, &size, &cap, roots[i])) goto done;
    while (size) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm term = stack[--size];
        if (tc_memo_get(&seen, term)) continue;
        if (!tc_memo_put(&seen, term, term)) goto done;
        if (tc_kind(terms, term) != TC_EXPRESSION) {
            if ((literals & (1u << tc_literal_class(terms, term))) &&
                !tc_push_u32(realloc, &items, &count, &available, term)) goto done;
            continue;
        }
        /* A sort annotation is not a literal suggestion. */
        if (literals && tc_form_head(terms, term, "inhabited") && tc_length(terms, term) <= 3) {
            if (tc_length(terms, term) == 3 && !tc_push_u32(realloc, &stack, &size, &cap, tc_item(terms, term, 2)))
                goto done;
            continue;
        }
        if (tc_free_name(terms, term)) {
            TcDecision closed = tc_locally_closed(terms, term);
            if (closed == TC_DECIDED_NO_MEMORY) goto done;
            if (closed == TC_DECIDED_ADMITTED &&
                !tc_push_u32(realloc, &items, &count, &available, term)) goto done;
            continue;
        }
        for (uint32_t j = tc_length(terms, term); j; --j) {
            TcTerm child = tc_item(terms, term, j - 1);
            if (((literals && j > 1) || tc_kind(terms, child) == TC_EXPRESSION) &&
                !tc_push_u32(realloc, &stack, &size, &cap, child)) goto done;
        }
    }
    if (count && (count > UINT32_MAX || !(*values = tc_expression(terms, items, (uint32_t)count)))) goto done;
    status = TC_DECIDED_ADMITTED;
done:
    free(stack);
    free(items);
    free(seen.slots);
    return status;
}

const TcConstructor *tc_constructor(const ProgramView *program, TcTerm head) {
    for (size_t i = 0; i < program->constructors; ++i)
        if (program->constructor[i].head == head) return &program->constructor[i];
    return NULL;
}

/* Sort schemes declare the native Arrow constructor at their own
 * universe. Use its declaration, since the universe name can be fresh. */
TcTerm tc_sort_universe(TcTerms *terms, const ProgramView *program) {
    TcTerm arrow = tc_symbol(terms, "Arrow", 5);
    const TcConstructor *op = arrow ? tc_constructor(program, arrow) : NULL;
    if (!op || op->dependent) return 0;
    const TcContextPort *a = tc_port(program, arrow, 0, true);
    const TcContextPort *b = tc_port(program, arrow, 1, true);
    return a && b && tc_same_sort(terms, a->sort, op->type) &&
        tc_same_sort(terms, b->sort, op->type) ? op->type : 0;
}

/* A nullary type constructor has the same spelling as a sort name. */
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value) {
    if (arity(terms, value) == 1) {
        TcTerm head = tc_item(terms, value, 0);
        TcKind kind = tc_kind(terms, head);
        if (kind == TC_SYMBOL || kind == TC_STRING) return head;
    }
    return value;
}

/* These are the recursive sort positions of the built-in type formers.
 * The arguments of a user-defined family are terms. In particular an
 * index "Z" need not mean the same thing as the constructor ("Z"). */
typedef struct {
    TcTerm domain, body;
    bool bound;
} SortParts;

static SortParts sort_parts(const TcTerms *terms, TcTerm sort) {
    uint32_t width = arity(terms, sort);
    if (width == 2 && (tc_builtin_collection_kind(terms, sort) ||
                       head_is(terms, sort, "Multi") || head_is(terms, sort, "result")))
        return (SortParts){.body = tc_item(terms, sort, 1)};
    if (width == 3) {
        TcTerm domain = tc_item(terms, sort, 1), range = tc_item(terms, sort, 2);
        if (head_is(terms, sort, "Arrow")) return (SortParts){domain, range, false};
        if (head_is(terms, sort, "Pi") && arity(terms, range) == 2 &&
            tc_binder_tag(terms, range) == TC_BINDER_LAMBDA)
            return (SortParts){domain, tc_item(terms, range, 1), true};
    }
    return (SortParts){0};
}

bool tc_same_sort(const TcTerms *terms, TcTerm left, TcTerm right) {
    while (left != right) {
        left = tc_sort_value(terms, left);
        right = tc_sort_value(terms, right);
        if (left == right) return true;
        SortParts a = sort_parts(terms, left), b = sort_parts(terms, right);
        if (!a.body || !b.body || tc_item(terms, left, 0) != tc_item(terms, right, 0) ||
            !tc_same_sort(terms, a.domain, b.domain)) return false;
        left = a.body;
        right = b.body;
    }
    return true;
}

/* In an annotation a nullary sort is a name. When an open variable
 * stands for that sort in an object term, its value is the constructor
 * application. The same variable can occur in both roles in one rule. */
static TcTerm sort_view(TcTerms *terms, TcTerm sort, TcTerm pattern) {
    if (!sort) return 0;
    if (pattern && (tc_kind(terms, pattern) == TC_LOCAL || tc_kind(terms, pattern) == TC_UNKNOWN)) {
        if (tc_kind(terms, sort) == TC_SYMBOL || tc_kind(terms, sort) == TC_STRING)
            return tc_expression(terms, &sort, 1);
        return sort;
    }
    SortParts p = sort_parts(terms, sort);
    if (!p.body) return tc_sort_value(terms, sort);
    SortParts match = sort_parts(terms, pattern);
    TcTerm body = sort_view(terms, p.body, match.body);
    TcTerm domain = p.domain ? sort_view(terms, p.domain, match.domain) : 0;
    if (!body || (p.domain && !domain)) return 0;
    if (body == p.body && domain == p.domain) return sort;
    if (p.bound) {
        body = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
        if (!body) return 0;
    }
    TcTerm fields[] = {tc_item(terms, sort, 0), domain ? domain : body, body};
    return tc_expression(terms, fields, domain ? 3 : 2);
}

TcTerm tc_sort_form(TcTerms *terms, TcTerm sort) {
    return sort_view(terms, sort, 0);
}

/* A structural collection and a typed free name carry a sort in the
 * head itself. Here only the tag changes, never an index or a member. */
TcTerm tc_tagged_head(TcTerms *terms, TcTerm head, uint32_t count, TcTerm pattern) {
    if (arity(terms, head) != 2 || !(tc_builtin_collection_kind(terms, head) ||
        (count == 2 && head_is(terms, head, "Free")))) return head;
    TcTerm tag = tc_item(terms, head, 0), sort = tc_item(terms, head, 1);
    TcTerm written = arity(terms, pattern) == 2 && tc_item(terms, pattern, 0) == tag ?
        tc_item(terms, pattern, 1) : 0;
    TcTerm type = sort_view(terms, sort, written);
    if (!type || type == sort) return type ? head : 0;
    TcTerm pair[] = {tag, type};
    return tc_expression(terms, pair, 2);
}

/* A guard or a relation projection is (kind SORT operands...). The
 * kind and operands are significant even when two sorts agree. */
bool tc_same_annotated_form(const TcTerms *terms, TcTerm left, TcTerm right) {
    if (left == right) return true;
    uint32_t n = arity(terms, left);
    if (n < 2 || n != arity(terms, right) || tc_item(terms, left, 0) != tc_item(terms, right, 0) ||
        !tc_same_sort(terms, tc_item(terms, left, 1), tc_item(terms, right, 1))) return false;
    for (uint32_t i = 2; i < n; ++i)
        if (tc_item(terms, left, i) != tc_item(terms, right, i)) return false;
    return true;
}

/* The same comparison governs registration, requests and replay. Only
 * the declared columns are sorts. Values and their indices remain exact. */
bool tc_same_signature(const TcTerms *terms, TcTerm left, TcTerm right) {
    if (left == right) return true;
    uint32_t width = tc_length(terms, left);
    if (!width || width != tc_length(terms, right) || !tc_form_head(terms, left, "sorts") ||
        !tc_form_head(terms, right, "sorts")) return false;
    for (uint32_t i = 1; i < width; ++i)
        if (!tc_same_sort(terms, tc_item(terms, left, i), tc_item(terms, right, i))) return false;
    return true;
}

/* With a common relation name and signature, only a projection's
 * sort slot admits another spelling. Tuple order and selectors stay exact. */
bool tc_same_relation_body(const TcTerms *terms, TcTerm left, TcTerm right) {
    if (left == right) return true;
    uint32_t n = arity(terms, left);
    if (n < 3 || n != arity(terms, right) || tc_item(terms, left, 0) != tc_item(terms, right, 0))
        return false;
    bool projected = tc_form_head(terms, left, "relation-step");
    for (uint32_t i = 3; i < n; ++i) {
        TcTerm a = tc_item(terms, left, i), b = tc_item(terms, right, i);
        if (a != b && !(projected && tc_same_annotated_form(terms, a, b))) return false;
    }
    return true;
}

bool tc_telescope_field(const TcTerms *terms, TcTerm telescope, TcTerm *domain, TcTerm *abstraction) {
    if (arity(terms, telescope) != 3 || !tc_form_head(terms, telescope, "Pi")) return false;
    *domain = tc_sort_value(terms, tc_item(terms, telescope, 1));
    *abstraction = tc_item(terms, telescope, 2);
    return arity(terms, *abstraction) == 2 && tc_binder_tag(terms, *abstraction) == TC_BINDER_LAMBDA;
}

TcTerm tc_telescope_result(const TcTerms *terms, TcTerm telescope) {
    if (arity(terms, telescope) != 2 || !tc_form_head(terms, telescope, "result")) return 0;
    return tc_sort_value(terms, tc_item(terms, telescope, 1));
}

static TcDecision telescope_apply(TcTerms *terms, TcBinder **binder, TcTerm *telescope,
                                  TcTerm field, TcTerm *sort) {
    TcTerm abstraction;
    if (!tc_telescope_field(terms, *telescope, sort, &abstraction)) return TC_DECIDED_DECLINED;
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return TC_DECIDED_NO_MEMORY;
    *telescope = tc_binder_substitute(*binder, tc_item(terms, abstraction, 1), field);
    return *telescope ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static uint32_t constructor_fields(const TcTerms *terms, TcTerm value) {
    uint32_t length = arity(terms, value);
    return length ? length - 1 : 0;
}

/* A visible constructor telescope can be read one domain at a time.
 * It remains in its original binder context until the selected field
 * or result actually needs a concrete sort. If a field can expose the
 * next product, leave the original sequential opening in charge. */
static bool visible_telescope(const TcTerms *terms, TcTerm telescope, TcTerm value, uint32_t fields) {
    for (uint32_t i = 0; i < fields; ++i) {
        /* Legacy rule images encode a binding operation by an integer
         * in head position. Such a field might change a later scope. */
        TcTerm actual = tc_item(terms, value, i+1);
        TcKind kind = tc_kind(terms, actual);
        if (kind == TC_BINDING || (kind == TC_INTEGER && tc_value(terms, actual) < 0))
            return false;
        TcTerm domain, abstraction;
        if (!tc_telescope_field(terms, telescope, &domain, &abstraction)) return false;
        telescope = tc_item(terms, abstraction, 1);
    }
    return tc_telescope_result(terms, telescope) != 0;
}

static TcDecision telescope_image(TcTerms *terms, TcBinder **binder, TcTerm body,
                                  TcTerm value, uint32_t count, TcTerm expected, TcTerm *out) {
    if (!body) return TC_DECIDED_DECLINED;
    if (!count) {
        *out = tc_sort_value(terms, body);
        return *out ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return TC_DECIDED_NO_MEMORY;
    TcTerm image = tc_binder_readback_fields(*binder, body, value, 1, count, expected);
    *out = image ? tc_sort_value(terms, image) : 0;
    return *out ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* A prefix of the actual fields determines the next domain, or the result
 * once all fields have been supplied. */
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort) {
    if (!constructor->dependent || port > constructor->fields ||
        constructor_fields(terms, value) != constructor->fields) return TC_DECIDED_DECLINED;
    TcBinder *binder = NULL;
    TcTerm telescope = constructor->type;
    TcDecision status = TC_DECIDED_ADMITTED;
    if (port >= 8 && visible_telescope(terms, telescope, value, constructor->fields)) {
        TcTerm domain, abstraction;
        for (uint32_t i = 0; i < port; ++i) {
            if (!tc_telescope_field(terms, telescope, &domain, &abstraction))
                return TC_DECIDED_DECLINED;
            telescope = tc_item(terms, abstraction, 1);
        }
        if (port == constructor->fields)
            domain = tc_telescope_result(terms, telescope);
        else if (!tc_telescope_field(terms, telescope, &domain, &abstraction))
            return TC_DECIDED_DECLINED;
        status = telescope_image(terms, &binder, domain, value, port, 0, sort);
        tc_binder_free(binder);
        return status;
    }
    for (uint32_t i = 0; i < port && status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm domain;
        status = telescope_apply(terms, &binder, &telescope, tc_item(terms, value, i + 1), &domain);
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (port == constructor->fields) {
        *sort = tc_telescope_result(terms, telescope);
        return *sort ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    TcTerm abstraction;
    return tc_telescope_field(terms, telescope, sort, &abstraction) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

static TcTerm opened_sort(const TcSortEntry *opened, size_t count, TcTerm value) {
    for (size_t i = 0; i < count; ++i)
        if (opened[i].name == value) return opened[i].sort;
    return 0;
}

/* (dfa START (ACCEPT (LOW HIGH TARGET) ...) ...) uses zero-based
 * states and disjoint closed intervals of Unicode scalar codes. Check
 * the complete table before any query can borrow it. */
static bool natural_below(const TcTerms *terms, TcTerm value, uint32_t limit) {
    return tc_kind(terms, value) == TC_INTEGER && (uint64_t)tc_value(terms, value) < limit;
}

bool tc_token_table(const TcTerms *terms, TcTerm dfa) {
    uint32_t length = arity(terms, dfa);
    if (length < 3 || !head_is(terms, dfa, "dfa") ||
        !natural_below(terms, tc_item(terms, dfa, 1), length - 2)) return false;
    for (uint32_t i = 2; i < length; ++i) {
        TcTerm row = tc_item(terms, dfa, i);
        if (!arity(terms, row) || !natural_below(terms, tc_item(terms, row, 0), 2)) return false;
        uint32_t next = 0;
        for (uint32_t j = 1; j < arity(terms, row); ++j) {
            TcTerm e = tc_item(terms, row, j);
            if (arity(terms, e) != 3 ||
                !natural_below(terms, tc_item(terms, e, 0), 0x110000u) ||
                !natural_below(terms, tc_item(terms, e, 1), 0x110000u) ||
                !natural_below(terms, tc_item(terms, e, 2), length - 2)) return false;
            uint32_t lo = (uint32_t)tc_value(terms, tc_item(terms, e, 0));
            uint32_t hi = (uint32_t)tc_value(terms, tc_item(terms, e, 1));
            if (lo < next || lo > hi) return false;
            next = hi + 1;
        }
    }
    return true;
}

static bool accepts_token(const TcTerms *terms, TcTerm dfa, TcTerm value) {
    uint32_t state = (uint32_t)tc_value(terms, tc_item(terms, dfa, 1));
    size_t length;
    const uint8_t *bytes = (const uint8_t *)tc_bytes(terms, value, &length);
    for (size_t pos = 0; pos < length;) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(bytes, length, pos, &scalar, &width)) return false;
        pos += width;
        TcTerm row = tc_item(terms, dfa, 2 + state);
        uint32_t lo = 1, hi = tc_length(terms, row);
        while (lo < hi) {
            uint32_t j = lo + (hi - lo) / 2;
            TcTerm edge = tc_item(terms, row, j);
            if (tc_value(terms, tc_item(terms, edge, 1)) < scalar) lo = j + 1;
            else hi = j;
        }
        if (lo == tc_length(terms, row)) return false;
        TcTerm edge = tc_item(terms, row, lo);
        if (scalar < tc_value(terms, tc_item(terms, edge, 0))) return false;
        state = (uint32_t)tc_value(terms, tc_item(terms, edge, 2));
    }
    return tc_value(terms, tc_item(terms, tc_item(terms, dfa, state + 2), 0)) != 0;
}

/* Each carrier is a family of nullary values. The object sort, like
 * the arity of an operation, comes from the declaration in this stage. */
TcLiteralKind tc_literal_kind(const TcTerms *terms, TcTerm row) {
    if (arity(terms, row) == 3 && head_is(terms, row, "Token")) return TC_LITERAL_TOKEN;
    if (arity(terms, row) != 2) return TC_LITERAL_NONE;
    if (head_is(terms, row, "String")) return TC_LITERAL_STRING;
    if (head_is(terms, row, "Integer")) return TC_LITERAL_INTEGER;
    if (head_is(terms, row, "Double")) return TC_LITERAL_DOUBLE;
    if (head_is(terms, row, "Bool")) return TC_LITERAL_BOOL;
    return TC_LITERAL_NONE;
}

/* Transform decimal tokens have a dot regardless of the host's numeric
 * locale. Use the same thread-local convention when reading and when
 * printing generated values. Leave the caller's locale untouched. */
static pthread_once_t decimal_once = PTHREAD_ONCE_INIT;
static locale_t decimal_locale;

static void init_decimal_locale(void) {
    decimal_locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
}

static locale_t enter_decimal_locale(void) {
    pthread_once(&decimal_once, init_decimal_locale);
    return decimal_locale ? uselocale(decimal_locale) : (locale_t)0;
}

bool tc_parse_double(const char *text, size_t length, double *result) {
    locale_t previous = enter_decimal_locale();
    if (!previous) return false;
    char *end;
    *result = strtod(text, &end);
    uselocale(previous);
    return end == text + length && isfinite(*result);
}

/* Use one round-trippable spelling for a finite binary64 value. Keep
 * the sign of zero and the distinction from a whole-number token. */
TcTerm tc_double_literal(TcTerms *terms, double value) {
    char text[48];
    locale_t previous = enter_decimal_locale();
    if (!previous) return 0;
    int written = snprintf(text, sizeof text, "%.17g", value);
    uselocale(previous);
    if (written <= 0 || (size_t)written > sizeof text - 3) return 0;
    if (!strchr(text, '.')) {
        char *exponent = strchr(text, 'e');
        size_t point = exponent ? (size_t)(exponent - text) : (size_t)written;
        memmove(text + point + 2, text + point, (size_t)written - point);
        text[point] = '.';
        text[point + 1] = '0';
        written += 2;
    }
    return tc_symbol(terms, text, (size_t)written);
}

/* Signed decimal tokens with a decimal point or exponent. Integers
 * already have separate arbitrary-precision representations. */
bool tc_decimal_token(const char *s, size_t length) {
    size_t i = length && s[0] == '-';
    size_t start = i;
    while (i < length && s[i] >= '0' && s[i] <= '9') ++i;
    if (start == i || i == length) return false;
    if (s[i] == '.') {
        start = ++i;
        while (i < length && s[i] >= '0' && s[i] <= '9') ++i;
        if (i == start) return false;
    }
    if (i < length && (s[i] == 'e' || s[i] == 'E')) {
        ++i;
        if (i < length && (s[i] == '-' || s[i] == '+')) ++i;
        start = i;
        while (i < length && s[i] >= '0' && s[i] <= '9') ++i;
        if (i == start) return false;
    }
    return i == length;
}

TcLiteralKind tc_literal_class(const TcTerms *terms, TcTerm value) {
    switch (tc_kind(terms, value)) {
    case TC_STRING: return TC_LITERAL_STRING;
    case TC_INTEGER:
    case TC_BIG_INTEGER: return TC_LITERAL_INTEGER;
    case TC_SYMBOL: {
        size_t length;
        const char *s = tc_bytes(terms, value, &length);
        if ((length == 4 && !memcmp(s, "true", 4)) ||
            (length == 5 && !memcmp(s, "false", 5))) return TC_LITERAL_BOOL;
        if (tc_decimal_token(s, length)) return TC_LITERAL_DOUBLE;
        return TC_LITERAL_NONE;
    }
    default: return TC_LITERAL_NONE;
    }
}

/* Several sorts can carry the same literals. Checking uses the expected
 * sort. Synthesis requires a unique answer. */
static TcTerm literal_at_sort(const TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm expected,
                              bool unique) {
    TcTerm signature = program->object_signature, found = 0;
    if (!signature || tc_length(terms, signature) == 1) return 0;
    TcLiteralKind kind = tc_literal_class(terms, value);
    if (!kind) return 0;
    for (uint32_t i = 1; i < tc_length(terms, signature); ++i) {
        TcTerm row = tc_item(terms, signature, i);
        TcTerm sort = tc_item(terms, row, 1);
        if (expected && !tc_same_sort(terms, expected, sort)) continue;
        TcLiteralKind wanted = tc_literal_kind(terms, row);
        if (wanted == TC_LITERAL_TOKEN) {
            if (kind != TC_LITERAL_STRING || !accepts_token(terms, tc_item(terms, row, 2), value)) continue;
        } else if (wanted != kind) continue;
        if (!unique) return sort;
        if (found && !tc_same_sort(terms, found, sort)) return 0;
        found = sort;
    }
    return found;
}

TcTerm tc_literal_sort(const TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm expected) {
    return literal_at_sort(terms, program, value, expected, true);
}

/* An external point belonging to a later signature has no frontier
 * here. In particular there is no coverage proof from an empty list. */
bool tc_unavailable_point(const TcTerms *terms, const ProgramView *program, TcTerm value) {
    if (!program->object_signature || !arity(terms, value)) return false;
    TcTerm head = tc_item(terms, value, 0);
    return tc_kind(terms, head) == TC_STRING && !tc_constructor(program, head) &&
        !tc_collection_law(program->collection, program->collections, head);
}

TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                         const TcSortEntry *opened, size_t openings) {
    TcTerm head = arity(terms, value) ? tc_item(terms, value, 0) : 0;
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    if (law && law->sort) return law->sort;
    if (arity(terms, head) && tc_builtin_collection_kind(terms, head)) return head;
    TcTerm free = free_sort(terms, value, head);
    if (free) return free;
    if (!head && program->object_signature && tc_literal_class(terms, value)) {
        TcTerm literal = tc_literal_sort(terms, program, value, 0);
        if (literal) return literal;
    }
    TcTerm opened_type = opened_sort(opened, openings, value);
    if (opened_type) return opened_type;
    const TcConstructor *constructor = tc_constructor(program, head ? head : value);
    if (!constructor) return 0;
    if (!constructor->dependent) return constructor->type;
    TcTerm result;
    return tc_constructor_type_at(terms, constructor, value, constructor->fields, &result) == TC_DECIDED_ADMITTED ? result : 0;
}

TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    TcTerm payload = law ? law->rest : head;
    if (arity(terms, payload) == 2 && tc_builtin_collection_kind(terms, payload))
        return tc_item(terms, payload, 1);
    return law && law->flatten ? law->sort : 0;
}

static bool arrow_sort(const TcTerms *terms, TcTerm type, TcTerm *domain, TcTerm *range) {
    if (arity(terms, type) != 3 || !head_is(terms, type, "Arrow")) return false;
    *domain = tc_item(terms, type, 1);
    *range = tc_item(terms, type, 2);
    return true;
}

bool tc_variadic_arrow(const TcTerms *terms, TcTerm type) {
    TcTerm domain, range;
    return type && arrow_sort(terms, type, &domain, &range) &&
           arity(terms, domain) == 2 && tc_form_head(terms, domain, "Multi");
}

/* (@bind k body) at A* -> B contains a native k-fold abstraction over A.
 * The count distinguishes an empty telescope from a missing abstraction,
 * and a function-valued body from another parameter of this telescope. */
TcDecision tc_block_type(TcTerms *terms, TcTerm type, TcTerm block, TcTerm *body_type,
                         uint64_t *remaining) {
    if (!tc_variadic_arrow(terms, type) || arity(terms, block) != 3 ||
        !tc_form_head(terms, block, "@bind")) return TC_DECIDED_DECLINED;
    TcTerm size = tc_item(terms, block, 1);
    if (tc_kind(terms, size) != TC_INTEGER || tc_value(terms, size) < 0 ||
        tc_value(terms, size) > UINT32_MAX) return TC_DECIDED_DECLINED;
    uint32_t count = (uint32_t)tc_value(terms, size);
    TcTerm cursor = tc_item(terms, block, 2);
    TcTerm arrow[] = {tc_item(terms, type, 0), tc_item(terms, tc_item(terms, type, 1), 1),
                      tc_item(terms, type, 2)};
    for (uint32_t i = 0; i < count; ++i) {
        if (remaining) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
        }
        if (tc_binder_tag(terms, cursor) != TC_BINDER_LAMBDA || arity(terms, cursor) != 2)
            return TC_DECIDED_DECLINED;
        cursor = tc_item(terms, cursor, 1);
        arrow[2] = tc_expression(terms, arrow, 3);
        if (!arrow[2]) return TC_DECIDED_NO_MEMORY;
    }
    *body_type = arrow[2];
    return TC_DECIDED_ADMITTED;
}

static TcTerm weaken_sort(TcTerms *terms, TcBinder **binder, TcTerm sort, uint32_t amount) {
    if (!sort || !amount) return sort;
    if (!*binder) *binder = tc_binder_new(terms);
    return *binder ? tc_binder_shift(*binder, sort, amount) : 0;
}

static TcTerm applied_sort(TcTerms *terms, TcBinder **binder, TcTerm value) {
    if (tc_binder_tag(terms, value) != TC_BINDER_APPLY) return free_sort(terms, value, tc_item(terms, value, 0));
    TcTerm sort = applied_sort(terms, binder, tc_item(terms, value, 1)), domain;
    for (uint32_t i = 2; sort && i < tc_length(terms, value); ++i)
        if (tc_function_scope(terms, binder, sort, tc_item(terms, value, i), &domain, &sort) != TC_DECIDED_ADMITTED)
            sort = 0;
    return sort;
}

TcTerm tc_unknown_sort(TcTerms *terms, const ProgramView *program, TcTerm value) {
    if (!tc_unknown_value(terms, program, value)) return 0;
    TcBinder *binder = NULL;
    TcTerm sort = applied_sort(terms, &binder, value);
    tc_binder_free(binder);
    return sort;
}

TcDecision tc_function_scope(TcTerms *terms, TcBinder **binder, TcTerm type, TcTerm argument,
                             TcTerm *domain, TcTerm *range) {
    TcTerm abstraction;
    if (tc_telescope_field(terms, type, domain, &abstraction)) {
        *range = tc_item(terms, abstraction, 1);
        if (argument) {
            if (!*binder) *binder = tc_binder_new(terms);
            *range = *binder ? tc_binder_substitute(*binder, *range, argument) : 0;
        }
    } else {
        if (!arrow_sort(terms, type, domain, range) || tc_variadic_arrow(terms, type))
            return TC_DECIDED_DECLINED;
        if (!argument) *range = weaken_sort(terms, binder, *range, 1);
    }
    return *range ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

typedef struct {
    TcTerm value, sort, element, binder, head, telescope;
    uint32_t next, length;
    bool application, redex, reusable, covered, delayed;
    bool scoped;        /* a part has its sort from the question */
    bool reduces;       /* a part is an applied abstraction */
    TcTerm asked;       /* the sort in the question, zero if it is to be found */
    uint64_t allowance; /* the work left before this value */
} Formation;

/* What the parts owe to the question holds for every value around them. */
static void tell_parent(Formation *stack, size_t depth) {
    if (depth < 2) return;
    stack[depth - 2].scoped |= stack[depth - 1].scoped;
    stack[depth - 2].reduces |= stack[depth - 1].reduces;
}

/* A closed subtree is independent of its position in a proof. Propagate
 * dependence upward, including indices encoded by integer-headed forms.
 * A different requested sort always has to be checked afresh. The program
 * keeps the closed values that have their sort by the declarations alone. */
static TcTerm finish_field(TcTerms *terms, Formation *stack, size_t *depth, TcTermMemo *formed,
                           TcTermFacts *facts, uint64_t remaining) {
    tell_parent(stack, *depth);
    Formation *field = &stack[--*depth];
    if (field->reusable) tc_memo_put(formed, field->value, field->sort);
    else if (*depth) stack[*depth - 1].reusable = false;
    uint64_t work = field->allowance - remaining;
    if (facts && !field->scoped && field->asked == field->sort && work <= UINT32_MAX &&
        tc_locally_closed(terms, field->value) == TC_DECIDED_ADMITTED &&
        tc_locally_closed(terms, field->sort) == TC_DECIDED_ADMITTED) {
        TcTermFact *fact = tc_new_term_fact(facts, field->value);
        if (fact) {
            fact->sort = field->sort;
            fact->checking = (uint32_t)work;
            fact->reduces = field->reduces;
        }
    }
    return field->sort;
}

static TcDecision record_open_name(const TcTerms *terms, TcInferredScope *scope, TcTerm name, TcTerm sort) {
    if (tc_length(terms, name) != 2) return TC_DECIDED_DECLINED;
    TcTerm index = tc_item(terms, name, 1);
    if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0)
        return TC_DECIDED_DECLINED;
    size_t at = 0;
    while (at < scope->count) {
        TcSortEntry entry = scope->entry[at];
        if (entry.name == name)
            return tc_same_sort(terms, entry.sort, sort) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
        if (tc_value(terms, tc_item(terms, entry.name, 1)) > tc_value(terms, index)) break;
        ++at;
    }
    if (scope->count == scope->capacity) {
        if (scope->capacity > SIZE_MAX / 2 / sizeof(*scope->entry)) return TC_DECIDED_NO_MEMORY;
        size_t capacity = scope->capacity ? 2 * scope->capacity : 8;
        TcSortEntry *grown = realloc(scope->entry, capacity * sizeof(*grown));
        if (!grown) return TC_DECIDED_NO_MEMORY;
        scope->entry = grown;
        scope->capacity = capacity;
    }
    memmove(scope->entry + at + 1, scope->entry + at, (scope->count - at) * sizeof(*scope->entry));
    scope->entry[at] = (TcSortEntry){name, sort};
    ++scope->count;
    return TC_DECIDED_ADMITTED;
}

/* A missing expected sort asks the occurrence for its declared sort. */
static bool formed_sort(const TcTerms *terms, Formation *frame, TcTerm found) {
    if (!found) return false;
    if (!frame->sort) frame->sort = found;
    return tc_same_sort(terms, frame->sort, found);
}

/* A local name denotes its particular opening. A free name denotes an
 * object-language atom, compared by its spelling across symbol kinds. */
typedef struct {
    TcTerm local, atom;
    TcTerm parameters, name;
    bool literal, schematic_name, closed;
    bool *reduces;
} Absent;

/* The surrounding proof specifies which Free objects stand for arbitrary
 * terms. For all other Free objects the ordinary spelling test applies. */
static TcDecision support_parameter(const TcTerms *terms, TcTerm parameters, TcTerm name,
                                    uint64_t *remaining) {
    uint32_t count = tc_length(terms, parameters);
    for (uint32_t i = 1; i < count; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        if (tc_item(terms, parameters, i) == name) return TC_DECIDED_ADMITTED;
    }
    return TC_DECIDED_DECLINED;
}

/* A premise establishes both that its left operand denotes a name and
 * that this name is absent from the whole subject. A zero subject asks
 * only for the first fact. Keep literal and parameter occurrences apart. */
static TcDecision assumed_fresh(const TcTerms *terms, TcTerm premises, Absent absent, TcTerm subject,
                                uint64_t *remaining) {
    uint32_t count = tc_length(terms, premises);
    for (uint32_t i = 1; i < count; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm premise = tc_item(terms, premises, i);
        if (tc_form_head(terms, premise, absent.literal ? "fresh-literal" : "fresh") &&
            tc_length(terms, premise) == 4 && tc_item(terms, premise, 2) == absent.name &&
            (!subject || tc_item(terms, premise, 3) == subject)) return TC_DECIDED_ADMITTED;
    }
    return TC_DECIDED_DECLINED;
}

/* Check the fields as well as the result sort. A binder retains its domain
 * until its body has been checked. An application learns the function's
 * type first, then instantiates its codomain at each checked argument. */
static TcDecision operand_domain(TcTerms *terms, const ProgramView *program, TcBinder *binder,
                                 TcTerm spine, TcTerm target, TcTerm *domain);

/* No declaration mentions a name that was made for one question. A closed
 * value therefore keeps its sort in the scope of such names. */
static bool private_names(const TcTerms *terms, TcOpenScope scope) {
    for (size_t i = 0; i < scope.count; ++i)
        if (tc_binder_tag(terms, scope.name[i].name) != TC_BINDER_NAME &&
            !tc_is_private_name(terms, scope.name[i].name)) return false;
    return true;
}

static TcDecision inspect_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                                    TcTerm sort, TcOpenScope scope, TcInferredScope *infer,
                                    Absent absent, uint64_t *remaining) {
    /* At an applied lambda the state has no declared result head yet.
     * Its body synthesizes the sort after checking the first argument. */
    if (!value || !tc_ground(terms, value)) return TC_DECIDED_INTERRUPTED;
    if (!sort && !(absent.reduces && tc_binder_tag(terms, value) == TC_BINDER_APPLY))
        return TC_DECIDED_INTERRUPTED;
    size_t capacity = 16, depth = 1;
    Formation *stack = malloc(capacity * sizeof(*stack));
    if (!stack) return TC_DECIDED_NO_MEMORY;
    stack[0] = (Formation){.value = value, .sort = sort};
    TcDecision status = TC_DECIDED_ADMITTED;
    TcBinder *substitute = NULL;
    TcTerm result = 0;
    /* A proof may use the same free name at thousands of endpoints.
     * Only the original immutable question owns the name table. A
     * derived view with different hypotheses must enumerate its own. */
    TcTerm *shared = program->formed && program->formed->question == program ?
        program->formed->atoms : NULL;
    TcTerm constants = shared ? *shared : 0;
    bool general = !absent.local && !absent.atom;
    TcTermMemo *formed = general && !scope.count && !infer && program->formed ? program->formed->sort : NULL;
    /* A replay counts its own repetitions. Integer marks hide the binders
     * of a value from its record. */
    TcTermFacts *facts = general && !formed && !terms->integer_marks && private_names(terms, scope) ?
        tc_term_facts(terms, program) : NULL;
    while (depth) {
        Formation *frame = &stack[depth - 1];
        if (!frame->next) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            frame->asked = frame->sort;
            frame->allowance = (*remaining)--;
            const TcTermFact *fact = frame->sort ? tc_term_fact(facts, frame->value) : NULL;
            if (fact && fact->sort == frame->sort) {
                uint64_t parts = fact->checking - 1;
                if (parts > *remaining) { *remaining = 0; status = TC_DECIDED_INTERRUPTED; break; }
                *remaining -= parts;
                if (fact->reduces && absent.reduces) *absent.reduces = true;
                frame->reduces = fact->reduces;
                tell_parent(stack, depth);
                result = frame->sort;
                --depth;
                continue;
            }
            if (formed && frame->value < program->formed->count && frame->sort &&
                (tc_kind(terms, frame->sort) == TC_SYMBOL || tc_kind(terms, frame->sort) == TC_STRING) &&
                !tc_has_binding(terms, frame->value) && tc_binder_tag(terms, frame->value) == TC_SYNTAX) {
                if (tc_memo_get(formed, frame->value) == frame->sort) {
                    result = frame->sort;
                    --depth;
                    continue;
                }
                frame->reusable = true;
            }
            frame->length = arity(terms, frame->value);
            frame->head = frame->length ? tc_item(terms, frame->value, 0) : frame->value;
            frame->next = 1;
            /* A covered subtree still owes formation. Outside such a
             * subtree every field must independently satisfy freshness. */
            if (absent.parameters && !frame->covered) {
                TcDecision known = assumed_fresh(terms, program->proof_assumptions, absent, frame->value, remaining);
                if (known == TC_DECIDED_INTERRUPTED) { status = known; break; }
                frame->covered = known == TC_DECIDED_ADMITTED;
            }
            if (absent.local && absent.local == frame->value) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            TcBinderTag binding = tc_binder_tag(terms, frame->value);
            if (binding == TC_BINDER_NAME) {
                if (infer) {
                    if (!frame->sort) frame->sort = opened_sort(infer->entry, infer->count, frame->value);
                    if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                    status = record_open_name(terms, infer, frame->value, frame->sort);
                    if (status != TC_DECIDED_ADMITTED) break;
                } else if (!formed_sort(terms, frame, opened_sort(scope.name, scope.count, frame->value))) {
                    status = TC_DECIDED_DECLINED;
                    break;
                }
                result = finish_field(terms, stack, &depth, formed, facts, *remaining);
                continue;
            }
            if (binding == TC_BINDER_INDEX) {
                if (frame->length != 2) { status = TC_DECIDED_DECLINED; break; }
                TcTerm index = tc_item(terms, frame->value, 1);
                if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0) {
                    status = TC_DECIDED_DECLINED;
                    break;
                }
                uint64_t rank = (uint64_t)tc_value(terms, index);
                uint64_t skip = rank;
                TcTerm known = 0;
                for (size_t i = depth - 1; i; --i) {
                    if (!stack[i - 1].binder) continue;
                    if (!skip) { known = stack[i - 1].binder; break; }
                    --skip;
                }
                if (known && rank < UINT32_MAX) {
                    known = weaken_sort(terms, &substitute, known, (uint32_t)rank + 1);
                    if (!known) { status = TC_DECIDED_NO_MEMORY; break; }
                }
                if (!formed_sort(terms, frame, known)) { status = TC_DECIDED_DECLINED; break; }
                result = finish_field(terms, stack, &depth, formed, facts, *remaining);
                continue;
            }
            if (tc_form_head(terms, frame->value, "@bind")) {
                frame->reusable = false;
                status = tc_block_type(terms, frame->sort, frame->value, &frame->element, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                frame->next = 2;
            } else if (binding == TC_BINDER_LAMBDA) {
                if (frame->length != 2) { status = TC_DECIDED_DECLINED; break; }
                if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                status = tc_function_scope(terms, &substitute, frame->sort, 0, &frame->binder, &frame->element);
                if (status != TC_DECIDED_ADMITTED) break;
            } else if (binding == TC_BINDER_APPLY) {
                if (frame->length < 2) { status = TC_DECIDED_DECLINED; break; }
                /* A lambda in operator position checks against an arrow.
                 * Infer its input from the operand in the ambient scope.
                 * A discarded operand must also have a formation. */
                TcTerm function = tc_item(terms, frame->value, 1);
                if (tc_binder_tag(terms, function) == TC_BINDER_APPLY) {
                    if (!substitute) substitute = tc_binder_new(terms);
                    TcTerm flat = substitute ? tc_binder_append(substitute, function, frame->value, 2) : 0;
                    if (!flat) { status = TC_DECIDED_NO_MEMORY; break; }
                    tell_parent(stack, depth);
                    *frame = (Formation){.value = flat, .sort = frame->sort, .covered = frame->covered};
                    continue;
                }
                if (frame->length > 2 && tc_binder_tag(terms, function) == TC_BINDER_LAMBDA) {
                    if (tc_length(terms, function) != 2) { status = TC_DECIDED_DECLINED; break; }
                    frame->redex = frame->reduces = true;
                    frame->next = 2;
                    if (absent.reduces) *absent.reduces = true;
                } else frame->application = true;
            } else {
                if (!frame->length && program->object_signature) {
                    TcTerm given = frame->sort ? tc_sort_value(terms, frame->sort) : 0;
                    TcTerm literal = tc_literal_sort(terms, program, frame->value, given);
                    if (!literal && !given && tc_literal_class(terms, frame->value)) {
                        status = TC_DECIDED_INTERRUPTED;
                        break;
                    }
                    if (literal) {
                        frame->sort = literal;
                        result = finish_field(terms, stack, &depth, formed, facts, *remaining);
                        continue;
                    }
                }
                const TcConstructor *constructor = tc_constructor(program, frame->head);
                if (constructor && !frame->length && tc_kind(terms, frame->head) == TC_STRING) {
                    TcTerm universe = tc_sort_universe(terms, program);
                    TcTerm result_sort = constructor->dependent ?
                        tc_telescope_result(terms, constructor->type) : constructor->type;
                    if (!universe || !tc_same_sort(terms, result_sort, universe)) {
                        status = TC_DECIDED_DECLINED;
                        break;
                    }
                }
                if (constructor && constructor->dependent) {
                    if (constructor_fields(terms, frame->value) != constructor->fields) {
                        status = TC_DECIDED_DECLINED;
                        break;
                    }
                    frame->telescope = constructor->type;
                    frame->delayed = constructor->fields >= 8 &&
                        visible_telescope(terms, frame->telescope, frame->value, constructor->fields);
                } else {
                    TcTerm known = tc_formation_sort(terms, program, frame->value, scope.name, scope.count);
                    if (scope.count && opened_sort(scope.name, scope.count, frame->value)) frame->scoped = true;
                    if (!known) {
                        /* A closed signature settles undeclared rigid heads.
                         * An unknown or an ambiguous literal still needs context. */
                        TcKind k = tc_kind(terms, frame->head);
                        bool rigid = k == TC_STRING || k == TC_SYMBOL || k == TC_INTEGER || k == TC_BIG_INTEGER;
                        status = program->object_signature && !constructor && rigid &&
                            (frame->length || frame->sort) ? TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
                        break;
                    }
                    if (!formed_sort(terms, frame, known)) { status = TC_DECIDED_DECLINED; break; }
                    if (free_sort(terms, frame->value, frame->head)) {
                        if (absent.closed) {
                            if (!constants) {
                                status = tc_question_atoms(terms, program, 0, &constants, remaining);
                                if (status != TC_DECIDED_ADMITTED) break;
                                if (shared) *shared = constants;
                            }
                            uint32_t n = constants ? tc_length(terms, constants) : 0;
                            while (n && tc_item(terms, constants, n - 1) != frame->value) --n;
                            if (!n) { status = TC_DECIDED_DECLINED; break; }
                        }
                        frame->reusable = false;
                        frame->scoped = true;
                        if (absent.atom && !frame->covered) {
                            /* A parameter can acquire the tested atom, and
                             * a parameter name can acquire this free atom. */
                            if (absent.schematic_name) { status = TC_DECIDED_DECLINED; break; }
                            if (absent.parameters) {
                                TcDecision parameter = support_parameter(terms, absent.parameters,
                                    tc_item(terms, frame->value, 1), remaining);
                                if (parameter == TC_DECIDED_INTERRUPTED) { status = parameter; break; }
                                if (parameter == TC_DECIDED_ADMITTED) { status = TC_DECIDED_DECLINED; break; }
                            }
                            size_t length, expected;
                            const char *name = tc_bytes(terms, tc_item(terms, frame->value, 1), &length);
                            const char *forbidden = tc_bytes(terms, absent.atom, &expected);
                            if (length == expected && !memcmp(name, forbidden, length)) {
                                status = TC_DECIDED_DECLINED;
                                break;
                            }
                        }
                        result = finish_field(terms, stack, &depth, formed, facts, *remaining);
                        continue;
                    }
                    frame->element = tc_element_sort(terms, program, frame->head);
                    if (!frame->element) {
                        uint32_t fields = frame->length ? frame->length - 1 : 0;
                        for (size_t i = 0; i < program->ports; ++i) {
                            TcContextPort field = program->port[i];
                            if (field.equational && field.head == frame->head &&
                                field.port != UINT32_MAX && field.port >= fields) status = TC_DECIDED_DECLINED;
                        }
                        if (status != TC_DECIDED_ADMITTED) break;
                    }
                }
            }
        }
        if (frame->redex && frame->next == 3) {
            TcTerm function = tc_item(terms, frame->value, 1);
            TcTerm operand = tc_item(terms, frame->value, 2);
            if (!substitute) substitute = tc_binder_new(terms);
            TcTerm body = substitute ?
                tc_binder_substitute(substitute, tc_item(terms, function, 1), operand) : 0;
            if (body) body = tc_binder_append(substitute, body, frame->value, 3);
            if (!body) { status = TC_DECIDED_NO_MEMORY; break; }
            tell_parent(stack, depth);
            *frame = (Formation){.value = body, .sort = frame->sort, .covered = frame->covered};
            continue;
        }
        if (frame->application && frame->next == 2) frame->element = result;
        if (frame->next >= frame->length) {
            TcTerm result_sort = frame->telescope ? tc_telescope_result(terms, frame->telescope) : 0;
            if (frame->delayed) {
                status = telescope_image(terms, &substitute, result_sort, frame->value,
                                          frame->length-1, frame->sort, &result_sort);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if ((frame->telescope && !formed_sort(terms, frame, result_sort)) ||
                (frame->application && !formed_sort(terms, frame, frame->element))) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            result = finish_field(terms, stack, &depth, formed, facts, *remaining);
            continue;
        }
        uint32_t item = frame->next++;
        TcTerm child = tc_item(terms, frame->value, item), child_sort = frame->element;
        /* The rest of a collection can be unknown. Its sort is that of
         * the residual carrier, never that of a member. */
        if (child_sort && !frame->application && !frame->telescope &&
            arity(terms, child) == 2 && tc_form_head(terms, child, "@rest") &&
            tc_unknown_value(terms, program, tc_item(terms, child, 1))) {
            const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections,
                                                           frame->head);
            if (!law && !tc_builtin_collection_kind(terms, frame->head)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            child = tc_item(terms, child, 1);
            child_sort = law ? law->rest : frame->head;
        }
        bool scalar = frame->redex && program->object_signature && tc_literal_class(terms, child);
        if (frame->redex && (scalar || tc_binder_tag(terms, child) == TC_BINDER_LAMBDA)) {
            /* An abstraction or overloaded literal can check against
             * a domain determined by its uses in the function body. */
            if (!substitute) substitute = tc_binder_new(terms);
            if (!substitute) { status = TC_DECIDED_NO_MEMORY; break; }
            status = operand_domain(terms, program, substitute, frame->value, frame->sort, &child_sort);
            if (status != TC_DECIDED_ADMITTED) break;
            /* A discarded argument still requires a formation. No
             * particular typing of the unused value is observable. */
            if (scalar && !child_sort)
                child_sort = literal_at_sort(terms, program, child, 0, false);
        } else if (frame->application) {
            if (item == 1) child_sort = 0;
            else status = tc_function_scope(terms, &substitute, frame->element, child, &child_sort, &frame->element);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (frame->delayed) {
            TcTerm abstraction, domain;
            if (!tc_telescope_field(terms, frame->telescope, &domain, &abstraction)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            status = telescope_image(terms, &substitute, domain, frame->value,
                                     item-1, 0, &child_sort);
            if (status != TC_DECIDED_ADMITTED) break;
            frame->telescope = tc_item(terms, abstraction, 1);
        } else if (frame->telescope) {
            status = telescope_apply(terms, &substitute, &frame->telescope, child, &child_sort);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (!frame->redex && !child_sort) {
            const TcContextPort *field = tc_port(program, frame->head, item - 1, true);
            if (!field || !field->sort) {
                status = !field && program->object_signature && tc_kind(terms, frame->head) == TC_STRING ?
                    TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
                break;
            }
            if (field->body && tc_binder_tag(terms, child) != TC_BINDER_APPLY &&
                (tc_variadic_arrow(terms, field->sort)
                                ? !tc_form_head(terms, child, "@bind")
                                : tc_binder_tag(terms, child) != TC_BINDER_LAMBDA)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            child_sort = field->sort;
        }
        bool covered = frame->covered;
        if (depth == capacity) {
            if (capacity > SIZE_MAX / 2 / sizeof(*stack)) { status = TC_DECIDED_NO_MEMORY; break; }
            capacity *= 2;
            Formation *grown = realloc(stack, capacity * sizeof(*grown));
            if (!grown) { status = TC_DECIDED_NO_MEMORY; break; }
            stack = grown;
        }
        stack[depth++] = (Formation){.value = child, .sort = child_sort, .covered = covered};
    }
    tc_binder_free(substitute);
    free(stack);
    return status;
}

TcDecision tc_endpoint_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                                  TcTerm sort, TcOpenScope scope, bool *reduces, uint64_t *remaining) {
    *reduces = false;
    return inspect_formation(terms, program, value, sort, scope, NULL, (Absent){.reduces = reduces, .closed = program->reading_witness}, remaining);
}


TcDecision tc_formed_in(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    return inspect_formation(terms, program, value, sort, scope, NULL, (Absent){0}, remaining);
}

/* Synthesizing a local parameter cannot introduce a fresh free
 * constant. Opened binders remain available at their declared sorts. */
TcDecision tc_inhabitant_formed(TcTerms *terms, const ProgramView *program, TcTerm value,
                                TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    return inspect_formation(terms, program, value, sort, scope, NULL, (Absent){.closed = true}, remaining);
}

TcDecision tc_infer_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                              TcTerm sort, TcInferredScope *scope, uint64_t *remaining) {
    return inspect_formation(terms, program, value, sort, (TcOpenScope){0}, scope,
                             (Absent){.closed = program->reading_witness}, remaining);
}

/* A requested proof uses the support of both endpoints. Names supplied by
 * the caller must have the same formation sort at every occurrence. */
TcDecision tc_goal_scope(TcTerms *terms, const ProgramView *program, TcGoal goal,
                         TcInferredScope *opened, uint64_t *remaining) {
    TcDecision status = tc_infer_formation(terms, program, goal.source, goal.sort, opened, remaining);
    if (status == TC_DECIDED_ADMITTED && goal.target)
        status = tc_infer_formation(terms, program, goal.target, goal.target_sort ? goal.target_sort : goal.sort,
                                   opened, remaining);
    return status;
}

TcDecision tc_fresh_in(TcTerms *terms, const ProgramView *program, TcTerm name, bool literal, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    Absent absent = {0};
    if (!literal && opened_sort(scope.name, scope.count, name)) {
        absent.local = name;
    } else {
        absent.atom = literal ? name : tc_free_name(terms, name);
        if (!absent.atom) return TC_DECIDED_DECLINED;
        TcKind kind = tc_kind(terms, absent.atom);
        if (kind != TC_SYMBOL && kind != TC_STRING) return TC_DECIDED_DECLINED;
        TcTerm premises = program->proof_assumptions;
        if (premises && tc_length(terms, premises)) {
            TcTerm head = tc_item(terms, premises, 0);
            if (tc_form_head(terms, head, "parameters") && tc_length(terms, head) > 1) {
                absent.parameters = head;
                absent.name = name;
                absent.literal = literal;
                if (!literal) {
                    TcDecision parameter = support_parameter(terms, head, absent.atom, remaining);
                    if (parameter == TC_DECIDED_INTERRUPTED) return parameter;
                    absent.schematic_name = parameter == TC_DECIDED_ADMITTED;
                    if (absent.schematic_name) {
                        TcDecision valid = assumed_fresh(terms, premises, absent, 0, remaining);
                        if (valid != TC_DECIDED_ADMITTED) return valid;
                    }
                }
            }
        }
    }
    return inspect_formation(terms, program, value, sort, scope, NULL, absent, remaining);
}

TcDecision tc_formed_at(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, uint64_t *remaining) {
    return tc_formed_in(terms, program, value, sort, (TcOpenScope){0}, remaining);
}

static TcDecision telescope_prefix(TcTerms *terms, const ProgramView *program, TcTerm type,
                                     const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                                     TcTerm *next, uint64_t *remaining) {
    TcBinder *binder = NULL;
    TcTerm omitted = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < count && status == TC_DECIDED_ADMITTED; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm value = arguments[i], domain;
        if (!value && !omitted) omitted = tc_unknown(terms, 0);
        if (!value && !omitted) { status = TC_DECIDED_NO_MEMORY; break; }
        status = telescope_apply(terms, &binder, &type, value ? value : omitted, &domain);
        if (status == TC_DECIDED_ADMITTED && program && value && (!omitted || tc_ground(terms, domain)))
            status = tc_infer_formation(terms, program, value, domain, scope, remaining);
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!next) return tc_telescope_result(terms, type) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    TcTerm domain, abstraction;
    if (!tc_telescope_field(terms, type, &domain, &abstraction)) return TC_DECIDED_DECLINED;
    *next = omitted && !tc_ground(terms, domain) ? 0 : domain;
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_telescope_domain(TcTerms *terms, TcTerm type, const TcTerm *prefix,
                               uint32_t count, TcTerm *sort, uint64_t *remaining) {
    return telescope_prefix(terms, NULL, type, prefix, count, NULL, sort, remaining);
}

TcDecision tc_telescope_formed(TcTerms *terms, const ProgramView *program, TcTerm type,
                              const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                              uint64_t *remaining) {
    return telescope_prefix(terms, program, type, arguments, count, scope, NULL, remaining);
}

typedef struct TemplateScope {
    const struct TemplateScope *outer;
    TcTerm sort;
    TcTerm argument; /* present when this binder is being applied */
} TemplateScope;

typedef struct {
    TcTerm variable, sort;
    uint32_t arguments, port; /* zero port is the result */
} TemplateSort;

typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    TcBinder *binder;
    TcTerm operand;
    TemplateSort *sort;
    size_t count, capacity;
    TcDecision status;
} TemplateCheck;

static TcTerm variable_sort(const TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port) {
    for (size_t i = 0; i < check->count; ++i)
        if (check->sort[i].variable == variable && check->sort[i].arguments == arguments &&
            check->sort[i].port == port) return check->sort[i].sort;
    return 0;
}

static void constrain_sort(TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port, TcTerm sort) {
    if (!sort || check->status != TC_DECIDED_ADMITTED) return;
    TcTerm known = variable_sort(check, variable, arguments, port);
    if (known) {
        if (!tc_same_sort(check->terms, known, sort))
            check->status = TC_DECIDED_DECLINED;
        return;
    }
    if (check->count == check->capacity) {
        if (check->capacity > SIZE_MAX / 2 / sizeof(*check->sort)) {
            check->status = TC_DECIDED_NO_MEMORY;
            return;
        }
        size_t capacity = check->capacity ? 2 * check->capacity : 8;
        TemplateSort *grown = realloc(check->sort, capacity * sizeof(*grown));
        if (!grown) { check->status = TC_DECIDED_NO_MEMORY; return; }
        check->sort = grown;
        check->capacity = capacity;
    }
    check->sort[check->count++] = (TemplateSort){variable, sort, arguments, port};
}

static bool template_binder(TemplateCheck *check) {
    if (!check->binder) check->binder = tc_binder_new(check->terms);
    if (check->binder) return true;
    check->status = TC_DECIDED_NO_MEMORY;
    return false;
}

/* Apply the known arguments without evaluating a term or dropping any of
 * its written application sites. Rigid binders stay in their lexical order. */
static TcTerm scope_instance(TemplateCheck *check, TcTerm term, const TemplateScope *scope) {
    uint32_t index = 0;
    for (; term && scope; scope = scope->outer) {
        if (scope->argument) {
            term = template_binder(check) ? tc_binder_substitute_at(check->binder, term, index, scope->argument) : 0;
            if (!term) check->status = TC_DECIDED_NO_MEMORY;
        } else {
            ++index;
        }
    }
    return term;
}

static TcTerm template_weaken(TemplateCheck *check, TcTerm term, uint32_t amount) {
    if (!term || !amount) return term;
    TcTerm weakened = template_binder(check) ? tc_binder_shift(check->binder, term, amount) : 0;
    if (!weakened) check->status = TC_DECIDED_NO_MEMORY;
    return weakened;
}

static void compare_sorts(TemplateCheck *check, TcTerm left, TcTerm right, const TemplateScope *scope) {
    if (!left || !right || left == right || check->status != TC_DECIDED_ADMITTED) return;
    left = scope_instance(check, left, scope);
    right = scope_instance(check, right, scope);
    if (check->status == TC_DECIDED_ADMITTED && !tc_same_sort(check->terms, left, right))
        check->status = TC_DECIDED_DECLINED;
}

static TcTerm template_sort(TemplateCheck *check, TcTerm term, const TemplateScope *scope) {
    const TcTerms *terms = check->terms;
    if (tc_kind(terms, term) == TC_LOCAL) return variable_sort(check, term, 0, 0);
    if (tc_binder_tag(terms, term) == TC_BINDER_INDEX) {
        uint64_t index = (uint64_t)tc_value(terms, tc_item(terms, term, 1));
        for (uint64_t left = index; scope && left; --left) scope = scope->outer;
        if (!scope || !scope->sort || index >= UINT32_MAX) return 0;
        return template_weaken(check, scope->sort, (uint32_t)index + 1);
    }
    return tc_formation_sort(check->terms, check->program, term, NULL, 0);
}

static void check_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope);

static void check_telescope_template(TemplateCheck *check, const TcConstructor *constructor, TcTerm term,
                                     TcTerm sort, const TemplateScope *scope) {
    TcTerms *terms = check->terms;
    if (constructor_fields(terms, term) != constructor->fields) {
        check->status = TC_DECIDED_DECLINED;
        return;
    }
    TcBinder *substitute = NULL;
    TcTerm telescope = constructor->type;
    for (uint32_t i = 0; i < constructor->fields && check->status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm value = tc_item(terms, term, i + 1), domain;
        check->status = telescope_apply(terms, &substitute, &telescope, value, &domain);
        if (check->status == TC_DECIDED_ADMITTED) check_template(check, value, domain, scope);
    }
    tc_binder_free(substitute);
    compare_sorts(check, tc_telescope_result(terms, telescope), sort, scope);
}

static void check_lambda_application(TemplateCheck *check, TcTerm application, uint32_t i, TcTerm function,
                                      TcTerm sort, const TemplateScope *scope, const TemplateScope *body_scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    uint32_t binders = i - 2;
    if (i == arity(check->terms, application) || tc_binder_tag(check->terms, function) != TC_BINDER_LAMBDA) {
        check_template(check, function, i == arity(check->terms, application) ? template_weaken(check, sort, binders) : 0,
                       body_scope);
        return;
    }
    TcTerm argument = tc_item(check->terms, application, i);
    TemplateScope binder = {.outer = body_scope,
        .sort = template_weaken(check, template_sort(check, argument, scope), binders),
        .argument = template_weaken(check, argument, binders)};
    check_lambda_application(check, application, i + 1, tc_item(check->terms, function, 1), sort, scope, &binder);
}

static TcTerm substitute_scope(TemplateCheck *check, TcTerm sort, const TcBinderImage *image, uint32_t count) {
    if (!sort || !template_binder(check)) return 0;
    TcTerm result;
    TcDecision status = tc_binder_substitute_scope(check->binder, sort, image, count, &result);
    if (status == TC_DECIDED_NO_MEMORY) check->status = status;
    return result;
}

/* In a pattern occurrence a variable is applied to distinct rigid binders.
 * Read its port sorts in that argument context. Every later use substitutes
 * the whole argument tuple, since a port's sort can mention another port. */
static void check_contextual_application(TemplateCheck *check, TcTerm term, TcTerm sort,
                                         const TemplateScope *scope) {
    TcTerms *terms = check->terms;
    TcTerm variable = tc_item(terms, term, 1);
    uint32_t count = arity(terms, term) - 2;
    if (!count) { check_template(check, variable, sort, scope); return; }
    /* At a use of the hole in an applied lambda, argument types
     * constrain the arrow just as the result constrains its range.
     * Use only sorts independent of any additional local binders. */
    if (variable == check->operand && sort) {
        TcTerm type = substitute_scope(check, sort, NULL, 0);
        for (uint32_t i = count; type && i; --i) {
            TcTerm input = template_sort(check, tc_item(terms, term, i + 1), scope);
            input = substitute_scope(check, input, NULL, 0);
            if (!input) { type = 0; break; }
            TcTerm parts[] = {tc_symbol(terms, "Arrow", 5), input, type};
            type = parts[0] ? tc_expression(terms, parts, 3) : 0;
            if (!type) { check->status = TC_DECIDED_NO_MEMORY; return; }
        }
        if (type) constrain_sort(check, variable, 0, 0, type);
    }
    TcBinderImage small[16];
    TcBinderImage *image = count <= 8 ? small : calloc(count, 2 * sizeof(*image));
    if (!image) { check->status = TC_DECIDED_NO_MEMORY; return; }
    TcBinderImage *inverse = image + count;
    bool pattern = true;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm argument = tc_item(terms, term, i + 2);
        image[i] = (TcBinderImage){count - 1 - i, argument};
        if (!pattern) continue;
        TcTerm candidate = scope_instance(check, argument, scope);
        pattern = tc_binder_tag(terms, candidate) == TC_BINDER_INDEX;
        if (!pattern) continue;
        uint32_t index = (uint32_t)tc_value(terms, tc_item(terms, candidate, 1));
        for (uint32_t j = 0; j < i; ++j) pattern &= inverse[j].index != index;
        if (pattern) {
            TcTerm rank = tc_integer(terms, count - 1 - i);
            TcTerm bound = rank ? tc_binding_form(terms, TC_BINDER_INDEX, &rank, 1) : 0;
            if (!bound) { check->status = TC_DECIDED_NO_MEMORY; break; }
            inverse[i] = (TcBinderImage){index, bound};
        }
    }
    for (uint32_t i = 0; i <= count && check->status == TC_DECIDED_ADMITTED; ++i) {
        uint32_t port = i == count ? 0 : i + 1;
        TcTerm observed = port ? template_sort(check, image[i].value, scope) : sort;
        TcTerm abstract = variable_sort(check, variable, count, port);
        if (!abstract && pattern && observed) {
            TcTerm instance = scope_instance(check, observed, scope);
            abstract = substitute_scope(check, instance, inverse, count);
            constrain_sort(check, variable, count, port, abstract);
        }
        TcTerm expected = substitute_scope(check, abstract, image, count);
        if (port) check_template(check, image[i].value, expected, scope);
        else compare_sorts(check, observed, expected, scope);
    }
    if (image != small) free(image);
}

static void check_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    const TcTerms *terms = check->terms;
    if (tc_kind(terms, term) == TC_LOCAL) {
        TcTerm instance = scope_instance(check, sort, scope);
        constrain_sort(check, term, 0, 0, substitute_scope(check, instance, NULL, 0));
        return;
    }
    uint32_t fields = arity(terms, term);
    TcBinderTag binding = tc_binder_tag(terms, term);
    if (tc_form_head(terms, term, "@bind")) {
        TcTerm inside;
        if (sort) {
            check->status = tc_block_type(check->terms, sort, term, &inside, NULL);
            if (check->status == TC_DECIDED_ADMITTED)
                check_template(check, tc_item(terms, term, 2), inside, scope);
        }
        return;
    }
    if (tc_variadic_arrow(terms, sort) && binding == TC_BINDER_LAMBDA) {
        check->status = TC_DECIDED_DECLINED;
        return;
    }
    if (binding == TC_BINDER_APPLY) {
        TcTerm function = tc_item(terms, term, 1);
        TcTerm type = template_sort(check, function, scope);
        if (!type && tc_kind(terms, function) == TC_LOCAL) {
            check_contextual_application(check, term, sort, scope);
            return;
        }
        for (uint32_t i = 2; i < fields && check->status == TC_DECIDED_ADMITTED; ++i) {
            TcTerm argument = tc_item(terms, term, i), domain = 0;
            if (type) {
                check->status = tc_function_scope(check->terms, &check->binder, type, argument, &domain, &type);
                if (check->status != TC_DECIDED_ADMITTED) return;
            }
            check_template(check, argument, domain, scope);
        }
        compare_sorts(check, sort, type, scope);
        check_lambda_application(check, term, 2, function, sort, scope, scope);
        return;
    }
    if (binding == TC_SYNTAX) {
        const TcConstructor *constructor = tc_constructor(check->program, fields ? tc_item(terms, term, 0) : term);
        if (constructor && constructor->dependent) {
            check_telescope_template(check, constructor, term, sort, scope);
            return;
        }
    }
    TcTerm known = template_sort(check, term, scope);
    compare_sorts(check, sort, known, scope);
    if (check->status != TC_DECIDED_ADMITTED) return;
    if (binding == TC_BINDER_LAMBDA) {
        TcTerm domain = 0, range = 0;
        TcDecision status = tc_function_scope(check->terms, &check->binder, sort, 0, &domain, &range);
        if (status == TC_DECIDED_NO_MEMORY) { check->status = status; return; }
        TemplateScope binder = {.outer = scope, .sort = domain};
        check_template(check, tc_item(terms, term, 1), range, &binder);
        return;
    }
    if (binding != TC_SYNTAX || !fields || tc_free_name(terms, term)) return;
    TcTerm head = tc_item(terms, term, 0);
    TcTerm element = tc_element_sort(terms, check->program, head);
    const TcCollectionLaw *law = tc_collection_law(check->program->collection, check->program->collections, head);
    for (uint32_t i = 1; i < fields && check->status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm child = tc_item(terms, term, i);
        if ((law || tc_builtin_collection_kind(terms, head)) && arity(terms, child) == 2 &&
            tc_form_head(terms, child, "@rest")) {
            check_template(check, tc_item(terms, child, 1), law ? law->rest : (element ? head : 0), scope);
        } else {
            const TcContextPort *port = element ? NULL : tc_port(check->program, head, i - 1, true);
            check_template(check, child, port ? port->sort : element, scope);
        }
    }
}

static TcDecision operand_domain(TcTerms *terms, const ProgramView *program, TcBinder *binder,
                                 TcTerm spine, TcTerm target, TcTerm *domain) {
    TcTerm variable = tc_local(terms, 0);
    TcTerm fn = tc_item(terms, spine, 1);
    TcTerm body = variable ? tc_binder_substitute(binder, tc_item(terms, fn, 1), variable) : 0;
    body = body ? tc_binder_append(binder, body, spine, 3) : 0;
    if (!body) return TC_DECIDED_NO_MEMORY;
    TemplateCheck check = {.terms = terms, .program = program, .operand = variable, .status = TC_DECIDED_ADMITTED};
    check_template(&check, body, target, NULL);
    *domain = variable_sort(&check, variable, 0, 0);
    tc_binder_free(check.binder);
    free(check.sort);
    return check.status;
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope);

static void check_scope_template(TemplateCheck *check, TcTerm sorts, uint32_t i, TcTerm body,
                                 const TemplateScope *scope) {
    if (i >= arity(check->terms, sorts)) {
        check_premise_template(check, body, scope);
        return;
    }
    TemplateScope binder = {.outer = scope, .sort = tc_item(check->terms, sorts, i)};
    check_scope_template(check, sorts, i + 1, tc_item(check->terms, body, 1), &binder);
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    const TcTerms *terms = check->terms;
    TcTerm annotation = tc_item(terms, goal, 1);
    if (tc_form_head(terms, goal, "scope")) {
        check_scope_template(check, annotation, 1, tc_item(terms, goal, 2), scope);
    } else if (tc_form_head(terms, goal, "each")) {
        check_template(check, tc_item(terms, goal, 2), annotation, scope);
        TemplateScope member = {.outer = scope, .sort = tc_item(terms, annotation, 1)};
        check_premise_template(check, tc_item(terms, tc_item(terms, goal, 3), 1), &member);
    } else if (tc_form_head(terms, goal, "when")) {
        for (uint32_t i = 1; i < arity(terms, goal); ++i) check_premise_template(check, tc_item(terms, goal, i), scope);
    } else if (tc_transition_premise(terms, goal, NULL)) {
        TcTerm source, target;
        if (tc_decode_endpoint_sorts(terms, annotation, &source, &target)) {
            check_template(check, tc_item(terms, goal, 2), source, scope);
            check_template(check, tc_item(terms, goal, 3), target, scope);
        }
    } else if (tc_form_head(terms, goal, "relation")) {
        TcTerm sorts = tc_item(terms, goal, 2);
        for (uint32_t i = 3; i < arity(terms, goal); ++i)
            check_template(check, tc_item(terms, goal, i), tc_item(terms, sorts, i - 2), scope);
    } else if (tc_form_head(terms, goal, "fresh") || tc_form_head(terms, goal, "fresh-literal")) {
        check_template(check, tc_item(terms, goal, 3), annotation, scope);
    } else if (tc_form_head(terms, goal, "inhabited") && arity(terms, goal) == 3) {
        check_template(check, tc_item(terms, goal, 2), annotation, scope);
    }
}

/* A contextual variable uses the same argument telescope in every occurrence.
 * Check declarations before beta reduction can erase an ill-sorted argument.
 * An additional pass propagates sorts learned from later template sites. */
static TcDecision check_contextual_template(TcTerms *terms, const ProgramView *program, const TcStoredRule *rule) {
    if (rule->takes != 1 || rule->makes != 1 || rule->tells || rule->check_count) return TC_DECIDED_DECLINED;
    TemplateCheck check = {.terms = terms, .program = program, .status = TC_DECIDED_ADMITTED};
    const TcTerm *pattern = program->term + rule->terms;
    size_t previous;
    do {
        previous = check.count;
        check_template(&check, pattern[0], rule->sort, NULL);
        check_template(&check, pattern[rule->takes + rule->reads + 2 * rule->tells], rule->target_sort, NULL);
        for (uint32_t i = 0; i < rule->reads; ++i)
            check_premise_template(&check, pattern[rule->takes + i], NULL);
    } while (check.status == TC_DECIDED_ADMITTED && check.count != previous);
    tc_binder_free(check.binder);
    free(check.sort);
    return check.status;
}

TcDecision tc_check_contextual_templates(TcTerms *terms, const ProgramView *program, uint32_t *bad_rule) {
    for (uint32_t i = 0; i < program->rules; ++i) {
        const TcStoredRule *rule = &program->rule[i];
        if (!rule->contextual || !rule->sort) continue;
        TcDecision status = check_contextual_template(terms, program, rule);
        if (status != TC_DECIDED_ADMITTED) { *bad_rule = i; return status; }
    }
    return TC_DECIDED_ADMITTED;
}
