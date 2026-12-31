#define _POSIX_C_SOURCE 200809L
#include "tcalc_formation.h"
#include "../../src/utf8.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_cursor.h"
#include "tcalc_derivation.h"
#include "tcalc_digits.h"
#include "tcalc_lists.generated.h"
#include "tcalc_numbers.h"
#include "tcalc_pool.h"
#include "tcalc_term_memo.h"

#include <locale.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const TcContextPort *tc_port(const ProgramView *program, TcTerm head, uint32_t port, bool equational) {
    const TcContextPort *all = NULL;
    for (uint32_t i = tc_last_port(program, head); i; i = program->port_link[i - 1]) {
        const TcContextPort *field = &program->port[i - 1];
        if (field->head != head || field->equational != equational) continue;
        if (field->port == port) return field;
        if (field->port == UINT32_MAX) all = field;
    }
    return all;
}

static TcTerm free_sort(const TcTerms *terms, TcTerm value, TcTerm head) {
    if (tc_arity(terms, value) != 2 || tc_arity(terms, head) != 2 || !tc_form_head(terms, head, "Free")) return 0;
    TcKind name = tc_kind(terms, tc_item(terms, value, 1));
    return name == TC_SYMBOL || name == TC_STRING ? tc_item(terms, head, 1) : 0;
}

TcTerm tc_free_name(const TcTerms *terms, TcTerm value) {
    TcTerm head = tc_arity(terms, value) ? tc_item(terms, value, 0) : 0;
    return free_sort(terms, value, head) ? tc_item(terms, value, 1) : 0;
}

/* The free name that a value is, or that it applies to arguments. */
static TcTerm applied_free_name(const TcTerms *terms, TcTerm value) {
    while (tc_binder_tag(terms, value) == TC_BINDER_APPLY && tc_arity(terms, value) > 1) value = tc_item(terms, value, 1);
    return tc_free_name(terms, value) ? value : 0;
}

/* Free collection names are schematic unless the caller reads them as
 * fixed constants. An explicit parameter always stays schematic. */
static bool names_collection(const TcTerms *terms, TcTerm name) {
    TcTerm sort = tc_item(terms, tc_item(terms, name, 0), 1);
    while (tc_arity(terms, sort) == 3 && tc_form_head(terms, sort, "Arrow")) sort = tc_item(terms, sort, 2);
    return tc_builtin_collection_kind(terms, sort) != TC_NOT_COLLECTION;
}

/* A parameter of a schematic question stands for any value. */
bool tc_unknown_value(const TcTerms *terms, const ProgramView *program, TcTerm value) {
    TcTerm atom = applied_free_name(terms, value), name = atom ? tc_free_name(terms, atom) : 0;
    if (!name) return false;
    TcTerm parameters = program->proof_assumptions ? tc_item(terms, program->proof_assumptions, 0) : 0;
    if (!tc_form_head(terms, parameters, "parameters")) parameters = 0;
    for (uint32_t i = 1; i < tc_length(terms, parameters); ++i)
        if (tc_item(terms, parameters, i) == name) return true;
    return !program->rigid_free_collections && names_collection(terms, atom);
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
            !tc_push_u32(tc_memory_bytes, &stack, &size, &cap, p)) goto done;
    }
    for (size_t i = 0; i < program->relations; ++i)
        if (!tc_push_u32(tc_memory_bytes, &stack, &size, &cap, program->relation[i])) goto done;
    for (size_t i = 0; i < sizeof roots / sizeof *roots; ++i)
        if (roots[i] && !tc_push_u32(tc_memory_bytes, &stack, &size, &cap, roots[i])) goto done;
    while (size) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm term = stack[--size];
        if (tc_memo_get(&seen, term)) continue;
        if (!tc_memo_put(&seen, term, term)) goto done;
        if (tc_kind(terms, term) != TC_EXPRESSION) {
            if ((literals & (1u << tc_literal_class(terms, term))) &&
                !tc_push_u32(tc_memory_bytes, &items, &count, &available, term)) goto done;
            continue;
        }
        /* A sort annotation is not a literal suggestion. */
        if (literals && tc_form_head(terms, term, "inhabited") && tc_length(terms, term) <= 3) {
            if (tc_length(terms, term) == 3 &&
                !tc_push_u32(tc_memory_bytes, &stack, &size, &cap, tc_item(terms, term, 2))) goto done;
            continue;
        }
        if (tc_free_name(terms, term)) {
            TcDecision closed = tc_locally_closed(terms, term);
            if (closed == TC_DECIDED_NO_MEMORY) goto done;
            if (closed == TC_DECIDED_ADMITTED &&
                !tc_push_u32(tc_memory_bytes, &items, &count, &available, term)) goto done;
            continue;
        }
        TcTerm digit[3];
        if (tc_is_number(terms, term) && tc_digits_constructors(terms, digit)) {
            if ((literals || tc_kind(terms, digit[0]) == TC_EXPRESSION) &&
                !tc_push_u32(tc_memory_bytes, &stack, &size, &cap, digit[0])) goto done;
            continue;
        }
        for (uint32_t j = tc_length(terms, term); j; --j) {
            TcTerm child = tc_item(terms, term, j - 1);
            if (((literals && j > 1) || tc_kind(terms, child) == TC_EXPRESSION) &&
                !tc_push_u32(tc_memory_bytes, &stack, &size, &cap, child)) goto done;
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
    for (uint32_t i = tc_last_constructor(program, head); i; i = program->constructor_link[i - 1])
        if (program->constructor[i - 1].head == head) return &program->constructor[i - 1];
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
    return a && b && a->sort == op->type && b->sort == op->type ? op->type : 0;
}

/* A nullary type constructor has the same spelling as a sort name. */
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value) {
    if (tc_arity(terms, value) == 1) {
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
    uint32_t width = tc_arity(terms, sort);
    if (width == 2 && (tc_builtin_collection_kind(terms, sort) ||
                       tc_form_head(terms, sort, "Multi") || tc_form_head(terms, sort, "result")))
        return (SortParts){.body = tc_item(terms, sort, 1)};
    if (width == 3) {
        TcLeadingItems row = tc_binary_items(terms, sort);
        TcTerm domain = row.first, range = row.second;
        if (tc_symbol_is(terms, row.label, "Arrow")) return (SortParts){domain, range, false};
        if (tc_symbol_is(terms, row.label, "Pi") && tc_arity(terms, range) == 2 &&
            tc_binder_tag(terms, range) == TC_BINDER_LAMBDA)
            return (SortParts){domain, tc_item(terms, range, 1), true};
    }
    return (SortParts){0};
}

/* The words at the head of a sort or of a value that the calculus itself has. */
static bool calculus_word(const TcTerms *terms, TcTerm head) {
    static const char *const words[] = {"Arrow", "Pi", "Multi", "HashBag", "HashSet", "Vec", "result"};
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t length;
    const char *name = tc_bytes(terms, head, &length);
    for (size_t i = 0; i < sizeof words / sizeof *words; ++i)
        if (length == strlen(words[i]) && !memcmp(name, words[i], length)) return true;
    return tc_builtin_collection_kind(terms, head) != TC_NOT_COLLECTION;
}

bool tc_sort_of_terms(const TcTerms *terms, TcTerm sort) {
    uint32_t width = tc_arity(terms, sort);
    if (!width || !calculus_word(terms, tc_item(terms, sort, 0))) return true;
    if (width != 2 || tc_builtin_collection_kind(terms, sort) != TC_VECTOR) return false;
    TcKind element = tc_kind(terms, tc_sort_value(terms, tc_item(terms, sort, 1)));
    return element == TC_SYMBOL || element == TC_STRING;
}

bool tc_first_order_sort(const TcTerms *terms, TcTerm sort) {
    for (SortParts parts; (parts = sort_parts(terms, sort)).domain; sort = parts.body)
        if (!tc_sort_of_terms(terms, parts.domain)) return false;
    return tc_sort_of_terms(terms, sort);
}

bool tc_first_order_telescope(const TcTerms *terms, TcTerm telescope) {
    TcTerm domain, abstraction;
    for (; tc_telescope_field(terms, telescope, &domain, &abstraction); telescope = tc_item(terms, abstraction, 1))
        if (!tc_first_order_sort(terms, domain)) return false;
    TcTerm result = tc_telescope_result(terms, telescope);
    return result && tc_sort_of_terms(terms, result);
}

bool tc_first_order_operation(const TcTerms *terms, const TcConstructor *operation) {
    TcKind kind = tc_kind(terms, operation->head);
    if ((kind != TC_SYMBOL && kind != TC_STRING) || calculus_word(terms, operation->head)) return false;
    return operation->dependent ? tc_first_order_telescope(terms, operation->type) : tc_sort_of_terms(terms, operation->type);
}

bool tc_first_order_program(const TcTerms *terms, const ProgramView *program) {
    if (program->collections || program->cancellation.outer) return false;
    for (size_t i = 0; i < program->constructors; ++i)
        if (!tc_first_order_operation(terms, &program->constructor[i])) return false;
    for (size_t i = 0; i < program->ports; ++i)
        if (program->port[i].equational && !tc_first_order_sort(terms, program->port[i].sort)) return false;
    return true;
}

static TcTerm sort_with_parts(TcTerms *terms, TcTerm sort, SortParts p, TcTerm domain, TcTerm body) {
    if (body == p.body && domain == p.domain) return sort;
    if (p.bound) body = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
    if (!body) return 0;
    TcTerm fields[] = {tc_item(terms, sort, 0), domain ? domain : body, body};
    return tc_expression(terms, fields, domain ? 3 : 2);
}

/* The one form of a sort, in which a nullary sort is its name. Sorts are
 * put in form where they are read and where an instance makes them, so
 * everywhere else two sorts are compared by number. */
TcTerm tc_sort_form(TcTerms *terms, TcTerm sort) {
    return sort && !tc_arity(terms, sort) ? sort : tc_sort_view(terms, sort, 0, TC_NULLARY_APPLIED);
}

/* An instance of an annotation is not in form when a variable of it also
 * stands in a term. Without memory the answer is no and the table has failed. */
bool tc_same_sort(TcTerms *terms, TcTerm left, TcTerm right) {
    if (left == right) return true;
    TcTerm form = tc_sort_form(terms, left);
    return form && form == tc_sort_form(terms, right);
}

static bool open_pattern(const TcTerms *terms, TcTerm pattern) {
    TcKind kind = pattern ? tc_kind(terms, pattern) : TC_SYMBOL;
    return kind == TC_LOCAL || kind == TC_UNKNOWN;
}

/* The patterns of the parts of a type former. An open variable has every
 * part of its value, a pattern of another shape has none. */
static SortParts pattern_parts(const TcTerms *terms, TcTerm pattern) {
    return open_pattern(terms, pattern) ? (SortParts){pattern, pattern, false} : sort_parts(terms, pattern);
}

/* A sort without parts at the place of a pattern. */
static TcTerm nullary_sort_view(TcTerms *terms, TcTerm sort, TcTerm pattern, TcNullaryValue value) {
    TcTerm name = tc_sort_value(terms, sort);
    TcKind kind = tc_kind(terms, name);
    bool applied = kind == TC_STRING || (kind == TC_SYMBOL && value == TC_NULLARY_APPLIED);
    return applied && open_pattern(terms, pattern) ? tc_expression(terms, &name, 1) : name;
}

/* A type former while its parts are written. */
typedef struct {
    TcTerm sort, pattern, domain;
    bool ranging;  /* the domain is done or absent, the body comes next */
} OpenSort;

/* The same sort as a pattern can match it, or in form without a pattern.
 * A closed part of the pattern keeps the spelling that it has.
 * A made sort can repeat a part many times over. After the first few parts
 * the finished ones are remembered, and the work follows the distinct ones. */
TcTerm tc_sort_view(TcTerms *terms, TcTerm sort, TcTerm pattern, TcNullaryValue value) {
    enum { PLAIN_PARTS = 64 };
    OpenSort small[8], *open = small;
    size_t depth = 0, capacity = sizeof small / sizeof *small, parts = 0;
    TcTripleMemo views = {0};
    TcTerm view = 0;
    while (sort) {
        SortParts p = sort_parts(terms, sort);
        bool closed = pattern && tc_ground(terms, pattern);
        view = 0;
        if (closed) view = tc_same_sort(terms, sort, pattern) ? pattern : tc_sort_form(terms, sort);
        else if (!p.body) view = nullary_sort_view(terms, sort, pattern, value);
        else if (++parts > PLAIN_PARTS) view = tc_triple_get(&views, 0, sort, pattern);
        if (!view) {
            if (closed || !p.body) break;
            if (depth == capacity) {
                OpenSort *grown = capacity > SIZE_MAX / 2 / sizeof(*grown) ? NULL :
                    realloc(open == small ? NULL : open, 2 * capacity * sizeof(*grown));
                if (!grown) { terms->failed = true; break; }
                if (open == small) memcpy(grown, small, sizeof small);
                open = grown;
                capacity *= 2;
            }
            SortParts match = pattern_parts(terms, pattern);
            open[depth++] = (OpenSort){.sort = sort, .pattern = pattern, .ranging = !p.domain};
            sort = p.domain ? p.domain : p.body;
            pattern = p.domain ? match.domain : match.body;
            continue;
        }
        for (sort = 0; view && depth && !sort;) {
            OpenSort *around = &open[depth - 1];
            p = sort_parts(terms, around->sort);
            if (around->ranging) {
                view = sort_with_parts(terms, around->sort, p, around->domain, view);
                if (parts > PLAIN_PARTS) tc_triple_put(&views, 0, around->sort, around->pattern, view);
                --depth;
            } else {
                around->domain = view;
                around->ranging = true;
                sort = p.body;
                pattern = pattern_parts(terms, around->pattern).body;
            }
        }
    }
    if (open != small) free(open);
    free(views.slots);
    return view;
}

/* A structural collection and a typed free name carry a sort in the
 * head of a form with COUNT items, (HashBag SORT) or (Free SORT). */
bool tc_sort_tag(const TcTerms *terms, TcTerm head, uint32_t count) {
    return tc_arity(terms, head) == 2 && (tc_builtin_collection_kind(terms, head) ||
                                       (count == 2 && tc_form_head(terms, head, "Free")));
}

/* Here only the tag changes, never an index or a member. */
TcTerm tc_tagged_head(TcTerms *terms, TcTerm head, uint32_t count, TcTerm pattern) {
    if (!tc_sort_tag(terms, head, count)) return head;
    TcTerm sort = tc_item(terms, head, 1);
    TcTerm type = tc_sort_view(terms, sort, tc_arity(terms, pattern) == 2 ? tc_item(terms, pattern, 1) : 0,
                               TC_NULLARY_APPLIED);
    if (!type || type == sort) return type ? head : 0;
    TcTerm pair[] = {tc_item(terms, head, 0), type};
    return tc_expression(terms, pair, 2);
}

/* The same comparison governs registration, requests and replay. Only
 * the declared columns are sorts. Values and their indices remain exact. */
bool tc_same_signature(TcTerms *terms, TcTerm left, TcTerm right) {
    if (left == right) return true;
    uint32_t width = tc_length(terms, left);
    if (!width || width != tc_length(terms, right) || !tc_form_head(terms, left, "sorts") ||
        !tc_form_head(terms, right, "sorts")) return false;
    for (uint32_t i = 1; i < width; ++i)
        if (!tc_same_sort(terms, tc_item(terms, left, i), tc_item(terms, right, i))) return false;
    return true;
}

bool tc_telescope_field(const TcTerms *terms, TcTerm telescope, TcTerm *domain, TcTerm *abstraction) {
    if (tc_arity(terms, telescope) != 3 || !tc_form_head(terms, telescope, "Pi")) return false;
    *domain = tc_sort_value(terms, tc_item(terms, telescope, 1));
    *abstraction = tc_item(terms, telescope, 2);
    return tc_arity(terms, *abstraction) == 2 && tc_binder_tag(terms, *abstraction) == TC_BINDER_LAMBDA;
}

TcTerm tc_telescope_result(const TcTerms *terms, TcTerm telescope) {
    if (tc_arity(terms, telescope) != 2 || !tc_form_head(terms, telescope, "result")) return 0;
    return tc_sort_value(terms, tc_item(terms, telescope, 1));
}

/* The rest of a telescope once its first field has a value, and the sort of
 * that field as the telescope has it. */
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
    uint32_t length = tc_arity(terms, value);
    return length ? length - 1 : 0;
}

/* A visible constructor telescope can be read one domain at a time.
 * It remains in its original binder context until the selected field
 * or result actually needs a concrete sort. If a field can expose the
 * next product, leave the original sequential opening in charge. */
static bool visible_telescope(const TcTerms *terms, TcTerm telescope, TcTerm value, uint32_t fields) {
    for (uint32_t i = 0; i < fields; ++i) {
        if (!tc_binder_prefix_argument(terms, tc_item(terms, value, i + 1))) return false;
        TcTerm domain, abstraction;
        if (!tc_telescope_field(terms, telescope, &domain, &abstraction)) return false;
        telescope = tc_item(terms, abstraction, 1);
    }
    return tc_telescope_result(terms, telescope) != 0;
}

/* Opening a domain and computing its sort are separate. A contextual
 * rule computes the domain in check_template, and its result is still
 * under the caller's lexical scope when compare_sorts receives it. */
static TcDecision telescope_readback(TcTerms *terms, TcBinder **binder, TcTerm body,
                                     TcTerm value, uint32_t count, TcTerm expected, TcTerm *out) {
    if (!body) return TC_DECIDED_DECLINED;
    if (count) {
        if (!*binder) *binder = tc_binder_new(terms);
        if (!*binder) return TC_DECIDED_NO_MEMORY;
        body = tc_binder_readback_fields(*binder, body, value, 1, count, expected);
    }
    *out = body;
    return body ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static TcDecision telescope_image(TcTerms *terms, TcBinder **binder, TcTerm body,
                                  TcTerm value, uint32_t count, TcTerm expected, TcTerm *out,
                                  uint64_t *remaining) {
    TcDecision status = telescope_readback(terms, binder, body, value, count, expected, out);
    return status == TC_DECIDED_ADMITTED ? tc_computed_sort(terms, binder, out, remaining) : status;
}

/* A prefix of the actual fields determines the next domain, or the result
 * once all fields have been supplied. */
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort, uint64_t *remaining) {
    if (!constructor->dependent || port > constructor->fields ||
        constructor_fields(terms, value) != constructor->fields) return TC_DECIDED_DECLINED;
    TcBinder *binder = NULL;
    TcTerm telescope = constructor->type;
    TcDecision status = TC_DECIDED_ADMITTED;
    if (port >= 2 && visible_telescope(terms, telescope, value, constructor->fields)) {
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
        status = telescope_image(terms, &binder, domain, value, port, 0, sort, remaining);
        tc_binder_free(binder);
        return status;
    }
    for (uint32_t i = 0; i < port && status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm domain;
        status = telescope_apply(terms, &binder, &telescope, tc_item(terms, value, i + 1), &domain);
    }
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm abstraction;
        *sort = port == constructor->fields ? tc_telescope_result(terms, telescope) : 0;
        status = *sort || tc_telescope_field(terms, telescope, sort, &abstraction)
            ? tc_computed_sort(terms, &binder, sort, remaining) : TC_DECIDED_DECLINED;
    }
    tc_binder_free(binder);
    return status;
}

static TcTerm opened_sort(const TcSortEntry *opened, size_t count, TcTerm value) {
    for (size_t i = 0; i < count; ++i)
        if (opened[i].name == value) return opened[i].sort;
    return 0;
}

/* The number of an opened name. */
static bool name_number(const TcTerms *terms, TcTerm name, int64_t *number) {
    if (tc_length(terms, name) != 2) return false;
    TcTerm index = tc_item(terms, name, 1);
    if (tc_kind(terms, index) != TC_INTEGER) return false;
    *number = tc_value(terms, index);
    return *number >= 0;
}

/* The place of a name in an inferred scope, or that of the next larger one. */
static size_t inferred_place(const TcTerms *terms, const TcInferredScope *scope, int64_t number) {
    size_t low = 0, high = scope->count;
    while (low < high) {
        size_t i = low + (high - low) / 2;
        if (tc_value(terms, tc_item(terms, scope->entry[i].name, 1)) < number) low = i + 1;
        else high = i;
    }
    return low;
}

TcTerm tc_name_sort(TcTerms *terms, const TcInferredScope *scope, TcTerm name) {
    int64_t number;
    if (!name_number(terms, name, &number)) return 0;
    size_t place = inferred_place(terms, scope, number);
    if (place < scope->count && scope->entry[place].name == name) return scope->entry[place].sort;
    return scope->bound ? scope->bound(terms, scope->around, number) : 0;
}

/* The sort of an opened name in the scope of a check. */
static TcTerm name_sort(TcTerms *terms, TcOpenScope scope, const TcInferredScope *infer, TcTerm name) {
    return infer ? tc_name_sort(terms, infer, name) : opened_sort(scope.name, scope.count, name);
}

/* (dfa START (ACCEPT (LOW HIGH TARGET) ...) ...) uses zero-based
 * states and disjoint closed intervals of Unicode scalar codes. Check
 * the complete table before any query can borrow it. */
static bool natural_below(const TcTerms *terms, TcTerm value, uint32_t limit) {
    return tc_kind(terms, value) == TC_INTEGER && (uint64_t)tc_value(terms, value) < limit;
}

bool tc_token_table(const TcTerms *terms, TcTerm dfa) {
    uint32_t length = tc_arity(terms, dfa);
    if (length < 3 || !tc_form_head(terms, dfa, "dfa") ||
        !natural_below(terms, tc_item(terms, dfa, 1), length - 2)) return false;
    for (uint32_t i = 2; i < length; ++i) {
        TcTerm row = tc_item(terms, dfa, i);
        if (!tc_arity(terms, row) || !natural_below(terms, tc_item(terms, row, 0), 2)) return false;
        uint32_t next = 0;
        for (uint32_t j = 1; j < tc_arity(terms, row); ++j) {
            TcTerm e = tc_item(terms, row, j);
            if (tc_arity(terms, e) != 3 ||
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
    if (tc_arity(terms, row) == 3 && tc_form_head(terms, row, "Token")) return TC_LITERAL_TOKEN;
    if (tc_arity(terms, row) != 2) return TC_LITERAL_NONE;
    if (tc_form_head(terms, row, "String")) return TC_LITERAL_STRING;
    if (tc_form_head(terms, row, "Integer")) return TC_LITERAL_INTEGER;
    if (tc_form_head(terms, row, "Double")) return TC_LITERAL_DOUBLE;
    if (tc_form_head(terms, row, "Bool")) return TC_LITERAL_BOOL;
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
size_t tc_format_double(char *text, size_t capacity, double value) {
    if (!text || capacity<4 || !isfinite(value)) return 0;
    locale_t previous = enter_decimal_locale();
    if (!previous) return 0;
    int written = snprintf(text, capacity, "%.17g", value);
    uselocale(previous);
    if (written <= 0 || (size_t)written > capacity - 3) return 0;
    if (!strchr(text, '.')) {
        char *exponent = strchr(text, 'e');
        size_t point = exponent ? (size_t)(exponent - text) : (size_t)written;
        memmove(text + point + 2, text + point, (size_t)written - point);
        text[point] = '.';
        text[point + 1] = '0';
        written += 2;
    }
    return (size_t)written;
}

TcTerm tc_double_literal(TcTerms *terms, double value) {
    char text[48];
    size_t written = tc_format_double(text, sizeof text, value);
    return written ? tc_symbol(terms, text, written) : 0;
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
        if (expected && expected != sort) continue;
        TcLiteralKind wanted = tc_literal_kind(terms, row);
        if (wanted == TC_LITERAL_TOKEN) {
            if (kind != TC_LITERAL_STRING || !accepts_token(terms, tc_item(terms, row, 2), value)) continue;
        } else if (wanted != kind) continue;
        if (!unique) return sort;
        if (found && found != sort) return 0;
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
    if (!program->object_signature || !tc_arity(terms, value)) return false;
    TcTerm head = tc_item(terms, value, 0);
    return tc_kind(terms, head) == TC_STRING && !tc_constructor(program, head) &&
        !tc_collection_law(program->collection, program->collections, head);
}

TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                         const TcSortEntry *opened, size_t openings, uint64_t *remaining) {
    TcTerm head = tc_arity(terms, value) ? tc_item(terms, value, 0) : 0;
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    if (law && law->sort) return law->sort;
    if (tc_arity(terms, head) && tc_builtin_collection_kind(terms, head)) return head;
    TcTerm free = free_sort(terms, value, head);
    if (free) return free;
    if (!head && program->object_signature && tc_literal_class(terms, value)) {
        TcTerm literal = tc_literal_sort(terms, program, value, 0);
        /* One of several sorts is not the sort of the literal, nor is that of a constant with its name. */
        if (literal || literal_at_sort(terms, program, value, 0, false)) return literal;
    }
    TcTerm opened_type = opened_sort(opened, openings, value);
    if (opened_type) return opened_type;
    const TcConstructor *constructor = tc_constructor(program, head ? head : value);
    if (!constructor) return 0;
    if (!constructor->dependent) return constructor->type;
    TcTerm result;
    return tc_constructor_type_at(terms, constructor, value, constructor->fields, &result, remaining) ==
        TC_DECIDED_ADMITTED ? result : 0;
}

TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    TcTerm payload = law ? law->rest : head;
    if (tc_arity(terms, payload) == 2 && tc_builtin_collection_kind(terms, payload))
        return tc_item(terms, payload, 1);
    return law && law->flatten ? law->sort : 0;
}

static bool arrow_sort(const TcTerms *terms, TcTerm type, TcTerm *domain, TcTerm *range) {
    TcLeadingItems row = tc_binary_items(terms, type);
    if (!tc_symbol_is(terms, row.label, "Arrow")) return false;
    *domain = row.first;
    *range = row.second;
    return true;
}

bool tc_variadic_arrow(const TcTerms *terms, TcTerm type) {
    TcTerm domain, range;
    return type && arrow_sort(terms, type, &domain, &range) &&
           tc_arity(terms, domain) == 2 && tc_form_head(terms, domain, "Multi");
}

/* (@bind k body) at A* -> B contains a native k-fold abstraction over A.
 * The count distinguishes an empty telescope from a missing abstraction,
 * and a function-valued body from another parameter of this telescope. */
TcDecision tc_block_type(TcTerms *terms, TcTerm type, TcTerm block, TcTerm *body_type,
                         uint64_t *remaining) {
    if (!tc_variadic_arrow(terms, type) || tc_arity(terms, block) != 3 ||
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
        if (tc_binder_tag(terms, cursor) != TC_BINDER_LAMBDA || tc_arity(terms, cursor) != 2)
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

/* The sort of a name applied to arguments, or of a name alone. */
static TcDecision applied_sort(TcTerms *terms, TcBinder **binder, TcTerm value, TcTerm *sort, uint64_t *remaining) {
    if (tc_binder_tag(terms, value) != TC_BINDER_APPLY) {
        *sort = free_sort(terms, value, tc_item(terms, value, 0));
        return TC_DECIDED_ADMITTED;
    }
    TcDecision status = applied_sort(terms, binder, tc_item(terms, value, 1), sort, remaining);
    for (uint32_t i = 2; status == TC_DECIDED_ADMITTED && *sort && i < tc_length(terms, value); ++i) {
        TcTerm domain;
        status = tc_function_scope(terms, binder, *sort, tc_item(terms, value, i), &domain, sort, remaining);
        if (status == TC_DECIDED_DECLINED) { *sort = 0; return TC_DECIDED_ADMITTED; }
    }
    return status;
}

TcDecision tc_unknown_sort(TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm *sort,
                           uint64_t *remaining) {
    *sort = 0;
    if (!tc_unknown_value(terms, program, value)) return TC_DECIDED_ADMITTED;
    TcBinder *binder = NULL;
    TcDecision status = applied_sort(terms, &binder, value, sort, remaining);
    tc_binder_free(binder);
    return status;
}

static TcDecision function_domain(const TcTerms *terms, TcTerm type, TcTerm *domain) {
    TcTerm range;
    return tc_telescope_field(terms, type, domain, &range) ||
        (arrow_sort(terms, type, domain, &range) && !tc_variadic_arrow(terms, type))
        ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

TcDecision tc_function_scope(TcTerms *terms, TcBinder **binder, TcTerm type, TcTerm argument,
                             TcTerm *domain, TcTerm *range, uint64_t *remaining) {
    TcTerm abstraction;
    if (tc_telescope_field(terms, type, domain, &abstraction)) {
        *range = tc_item(terms, abstraction, 1);
        if (argument) {
            if (!*binder) *binder = tc_binder_new(terms);
            *range = *binder ? tc_binder_substitute(*binder, *range, argument) : 0;
            return tc_computed_sort(terms, binder, range, remaining);
        }
    } else {
        if (!arrow_sort(terms, type, domain, range) || tc_variadic_arrow(terms, type))
            return TC_DECIDED_DECLINED;
        if (!argument) *range = weaken_sort(terms, binder, *range, 1);
    }
    return *range ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

typedef struct {
    TcTerm value, sort, element, head, telescope;
    TcTerm asked; /* the sort that is expected, zero to ask for it */
    uint32_t next, length;
    uint32_t app_from, app_count; /* pending Pi arguments in a delayed application spine */
    uint32_t around;   /* the binders around the term, as a chain of sorts */
    uint32_t inside;   /* the binders around its fields */
    TcNumberSet names; /* the opened names in the term with their sorts */
    bool application, redex, covered, delayed;
    bool replaced; /* its one field is the term that is checked in its place */
    bool kept;     /* its check can be remembered */
    bool atoms;    /* it contains a free atom */
    bool reduces;  /* it contains an applied abstraction */
} Formation;

/* A local name denotes its particular opening. A free name denotes an
 * object-language atom, compared by its spelling across symbol kinds. */
typedef struct {
    TcTerm local, atom;
    TcTerm parameters, name;
    bool literal, schematic_name, closed;
    bool found;         /* the name was found, so it is not absent */
    bool *reduces;
    TcTermMemo *unknowns; /* on a proposed output, the sort at each open position */
} Absent;

/* Pairs of two words by number, the first one with the number one. */
typedef struct {
    struct { uint32_t first, second; } *pair;
    uint32_t count, capacity;
    CettaMamRowIndex index;
} PairTable;

static CettaMamRowKey pair_key(const void *store, uint32_t number) {
    const PairTable *table = store;
    return (CettaMamRowKey){0, table->pair[number].first, table->pair[number].second};
}

/* Zero without memory. */
static uint32_t pair_number(PairTable *table, uint32_t first, uint32_t second) {
    CettaMamRowView rows = {table, pair_key};
    CettaMamRowKey key = {0, first, second};
    uint32_t number = cetta_mam_row_get(&table->index, rows, key);
    if (number) return number;
    if (table->count + 1 >= table->capacity) {
        if (table->capacity > UINT32_MAX / 2) return 0;
        uint32_t capacity = table->capacity ? 2 * table->capacity : 32;
        void *grown = tc_memory(table->pair, capacity, sizeof *table->pair);
        if (!grown) return 0;
        table->pair = grown;
        table->capacity = capacity;
    }
    number = table->count + 1;
    table->pair[number].first = first;
    table->pair[number].second = second;
    if (!cetta_mam_row_insert(&table->index, rows, key, number, tc_memory_refused)) return 0;
    table->count = number;
    table->pair = tc_moved(table->pair, (size_t)number + 1, table->capacity, sizeof *table->pair);
    return number;
}

static void free_pairs(PairTable *table) {
    free(table->pair);
    cetta_mam_row_release(&table->index);
    *table = (PairTable){0};
}

/* One successful check of a term at a sort, or of a term without one, which
 * finds its sort. It only compares the sort and takes it apart, and it reads
 * nothing but this: the declarations; for a free atom whether the question
 * has it; the sort of a name that an opened binder has left; and for an index
 * that no binder in the term binds the sort of its binder. Where all of these
 * are the same, the check has the same outcome, whatever else stands around
 * the term. */
typedef struct {
    TcTerm term, asked, sort;
    TcTerm atoms;       /* zero without a free atom in the term, else the question that has them, or ANY_ATOMS */
    uint32_t binders;   /* the binders around the term */
    TcNumberSet names;  /* its names, each with its sort */
    uint32_t declarations;
    bool reduces;
} FormedRow;
#define ANY_ATOMS UINT32_MAX

/* What the checks keep with a table of terms. A chain of binders is a pair of
 * the binders outside of the innermost one and its sort, as that is written
 * there. A name with its sort is a pair, too. A collection gives the numbers
 * of terms to others and empties all of it.
 * A term has a row for each way in which it was found formed, up to a few of
 * them. A row is never lost to another term: the terms of a graph can stand
 * in each other so often that the check of one that has lost its row costs
 * more than all the rest. */
enum { ROWS_OF_A_TERM = 8 };
typedef struct {
    TcTermReader reader; /* the first field: the table of terms calls through it */
    /* Units (FormationUnits): what is kept here saves so many, all that collections took away saved so many, and of these the
     * present operation has not used so many again. */
    uint64_t saves, taken, lost;
    FormedRow *row;
    size_t rows, used;
    uint32_t turn;
    PairTable binders, names;
    TcNumbers *sets;
    TcTermMemo computed; /* the sorts that apply something, each with its form */
    bool met_atoms;
} FormationNotes;

static void forget_rows(FormationNotes *notes) {
    free(notes->row);
    notes->row = NULL;
    notes->rows = notes->used = 0;
    free_pairs(&notes->names);
    tc_numbers_free(notes->sets);
    notes->sets = NULL;
}

static void forget_notes(TcTermReader *reader) {
    FormationNotes *notes = (FormationNotes *)reader;
    notes->taken += notes->saves;
    notes->lost += notes->saves;
    notes->saves = 0;
    forget_rows(notes);
    free_pairs(&notes->binders);
    free(notes->computed.slots);
    notes->computed = (TcTermMemo){0};
}

static void free_notes(void *owned) {
    FormationNotes *notes = owned;
    if (!notes) return;
    forget_notes(&notes->reader);
    free(notes);
}

void tc_formation_clear(TcTerms *terms) {
    FormationNotes *notes = terms->formed;
    if (!notes) return;
    tc_remove_reader(terms, &notes->reader);
    free_notes(notes);
    terms->formed = NULL;
    terms->free_formed = NULL;
}

static FormationNotes *formation_notes(TcTerms *terms) {
    if (!terms->formed) {
        FormationNotes *notes = tc_memory_zero(1, sizeof *notes);
        if (!notes) return NULL;
        notes->reader = (TcTermReader){terms->readers, forget_notes};
        terms->readers = &notes->reader;
        terms->formed = notes;
        terms->free_formed = free_notes;
    }
    return terms->formed;
}

bool tc_free_atoms_met(const TcTerms *terms) {
    const FormationNotes *notes = terms->formed;
    return notes && notes->met_atoms;
}

void tc_note_free_atoms_met(TcTerms *terms) {
    FormationNotes *notes = formation_notes(terms);
    if (notes) notes->met_atoms = true;
}

uint64_t tc_formation_saves(const TcTerms *terms) {
    const FormationNotes *notes = terms->formed;
    return notes ? notes->saves : 0;
}

void tc_formation_repeats(TcTerms *terms) {
    FormationNotes *notes = terms->formed;
    if (notes) notes->lost = notes->taken;
}

void tc_formation_clear_credit(TcTerms *terms) {
    FormationNotes *notes = terms ? terms->formed : NULL;
    if (notes) notes->taken = notes->lost = notes->saves = 0;
}

/* To find again what a collection took away is free, so nothing costs more because terms were dropped: whoever has a
 * unit left has the lost ones too, and spends them first. */
typedef struct { uint64_t own, all, lost, saves; } FormationUnits;

static FormationUnits begin_units(FormationNotes *notes, uint64_t *remaining) {
    FormationUnits units = {.own = *remaining, .lost = notes->lost, .saves = notes->saves};
    units.all = !units.own ? 0 : units.own < UINT64_MAX - units.lost ? units.own + units.lost : UINT64_MAX;
    *remaining = units.all;
    notes->lost = 0; /* what begins inside of this has them already */
    return units;
}

/* The same would cost `again` units now, and those are never free. */
static void end_units(FormationNotes *notes, const FormationUnits *units, uint64_t again, uint64_t *remaining) {
    uint64_t used = units->all - *remaining, saved = used > again ? used - again : 0;
    uint64_t nothing = saved < units->lost ? saved : units->lost;
    *remaining = units->own - (used - nothing);
    notes->lost = units->lost - nothing;
    notes->saves = units->saves + saved;
}

TcDecision tc_computed_sort(TcTerms *terms, TcBinder **binder, TcTerm *sort, uint64_t *remaining) {
    if (!*sort) return TC_DECIDED_NO_MEMORY;
    if (!tc_arity(terms, *sort)) return TC_DECIDED_ADMITTED;
    if (!(tc_node_fast(terms, *sort)->binder_flags & TC_INFO_HAS_APPLICATION)) {
        FormationNotes *notes = terms->formed;
        TcTerm key = *sort;
        if (notes) {
            TcTerm cached = tc_memo_get(&notes->computed, key);
            if (cached) { *sort = cached; return TC_DECIDED_ADMITTED; }
        }
        TcTerm form = tc_sort_form(terms, key);
        if (!form) return TC_DECIDED_NO_MEMORY;
        if (notes) {
            (void)tc_memo_put(&notes->computed, key, form);
            if (form != key) (void)tc_memo_put(&notes->computed, form, form);
        }
        *sort = form;
        return TC_DECIDED_ADMITTED;
    }
    FormationNotes *notes = formation_notes(terms);
    if (!notes) return TC_DECIDED_NO_MEMORY;
    TcTerm form = tc_memo_get(&notes->computed, *sort);
    if (!form) {
        if (!*binder) *binder = tc_binder_new(terms);
        if (!*binder) return TC_DECIDED_NO_MEMORY;
        FormationUnits units = begin_units(notes, remaining);
        TcDecision status = tc_binder_compute(*binder, *sort, remaining, &form);
        end_units(notes, &units, 0, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
        form = tc_sort_form(terms, form);
        if (!form || !tc_memo_put(&notes->computed, *sort, form)) return TC_DECIDED_NO_MEMORY;
    }
    *sort = form;
    return TC_DECIDED_ADMITTED;
}

static size_t row_place(TcTerm term, size_t rows) {
    return (size_t)((term * UINT64_C(0x9e3779b97f4a7c15)) >> 32) & (rows - 1);
}

/* Room for one more row, with at least half of the places empty. */
static bool room_for_row(FormationNotes *notes) {
    if (notes->used < notes->rows / 2) return true;
    if (notes->rows > SIZE_MAX / 2 / sizeof(FormedRow)) return false;
    size_t rows = notes->rows ? 2 * notes->rows : 64;
    FormedRow *grown = calloc(rows, sizeof *grown);
    if (!grown) return false;
    for (size_t i = 0; i < notes->rows; ++i) {
        if (!notes->row[i].term) continue;
        size_t at = row_place(notes->row[i].term, rows);
        while (grown[at].term) at = (at + 1) & (rows - 1);
        grown[at] = notes->row[i];
    }
    free(notes->row);
    notes->row = grown;
    notes->rows = rows;
    return true;
}

/* The binders to which the indices of a term refer have the same sorts in
 * both chains. An index beyond the end of a chain has none. */
static bool same_binders(const PairTable *binders, uint32_t a, uint32_t b, uint32_t range, uint32_t slots) {
    for (uint32_t i = 0; i < range && a != b; ++i) {
        if (!a || !b) return false;
        if ((slots >> i % 32 & 1) && binders->pair[a].second != binders->pair[b].second) return false;
        a = binders->pair[a].first;
        b = binders->pair[b].first;
    }
    return true;
}

/* One check and the scope in which it takes place. */
typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    TcOpenScope scope;
    TcInferredScope *infer;
    const Absent *absent;
    FormationNotes *notes;
    TcNumberSet agreed; /* names with sorts that they have in this scope */
    bool remembers;
} FormationCheck;

/* Without memory for the notes the check goes on without them. */
static TcNumberSet stop_remembering(FormationCheck *check) {
    forget_rows(check->notes);
    check->agreed = 0;
    check->remembers = false;
    return 0;
}

static TcNumberSet made_set(FormationCheck *check, TcNumberSet set) {
    return tc_numbers_failed(check->notes->sets) ? stop_remembering(check) : set;
}

static TcNumberSet with_names(FormationCheck *check, TcNumberSet a, TcNumberSet b) {
    if (a == b || !b || !check->remembers) return a;
    return a ? made_set(check, tc_numbers_union(check->notes->sets, a, b)) : b;
}

/* The set of this one name with its sort. */
static TcNumberSet one_name(FormationCheck *check, TcTerm name, TcTerm sort) {
    if (!check->remembers) return 0;
    FormationNotes *notes = check->notes;
    if (!notes->sets) notes->sets = tc_numbers_for_notes();
    uint32_t number = notes->sets ? pair_number(&notes->names, name, sort) : 0;
    return number ? made_set(check, tc_numbers_add(notes->sets, 0, number)) : stop_remembering(check);
}

/* The names have these sorts here as well. A name whose absence is asked for
 * does not have to be in a term that has it. */
static bool names_agree(FormationCheck *check, TcNumberSet names) {
    if (!names || names == check->agreed) return true;
    TcNumbers *sets = check->notes->sets;
    TcNumberSet others = made_set(check, tc_numbers_without(sets, names, check->agreed));
    if (!check->remembers) return false;
    for (TcNumbersWalk walk = tc_numbers_walk(others); tc_numbers_step(sets, &walk);) {
        for (uint64_t bits = walk.bits; bits; bits &= bits - 1) {
            uint32_t number = 64 * walk.word + tc_low_bit(bits);
            TcTerm name = check->notes->names.pair[number].first, sort = check->notes->names.pair[number].second;
            if (name == check->absent->local || name_sort(check->terms, check->scope, check->infer, name) != sort)
                return false;
        }
    }
    check->agreed = with_names(check, check->agreed, others);
    return check->remembers;
}

/* The row that answers for this term and sort at this place, if there is one. A
 * closed question must have every free atom of the term, and only a check in
 * the same question has seen to that. */
static bool formed_row(FormationCheck *check, TcTerm value, TcTerm asked, uint32_t around, TcTerm question,
                       uint32_t range, uint32_t slots, FormedRow *found) {
    FormationNotes *notes = check->notes;
    if (!notes->rows) return false;
    for (size_t i = row_place(value, notes->rows); notes->row[i].term; i = (i + 1) & (notes->rows - 1)) {
        *found = notes->row[i];
        if (found->term != value || found->asked != asked || found->declarations != check->program->declarations ||
            (found->atoms && check->absent->closed && found->atoms != question) ||
            !same_binders(&notes->binders, found->binders, around, range, slots)) continue;
        /* the next look at this place then compares only the two numbers */
        notes->row[i].binders = around;
        if (names_agree(check, found->names)) return true;
        if (!check->remembers) return false;
    }
    return false;
}

static void remember_formed(FormationCheck *check, const Formation *field, TcTerm question) {
    FormationNotes *notes = check->notes;
    if (!room_for_row(notes)) return;
    const FormedRow made = {.term = field->value, .asked = field->asked, .sort = field->sort,
                            .atoms = !field->atoms ? 0 : question ? question : ANY_ATOMS,
                            .binders = field->around, .names = field->names,
                            .declarations = check->program->declarations, .reduces = field->reduces};
    size_t place[ROWS_OF_A_TERM], i = row_place(made.term, notes->rows);
    uint32_t count = 0;
    for (; notes->row[i].term && count < ROWS_OF_A_TERM; i = (i + 1) & (notes->rows - 1)) {
        const FormedRow *row = &notes->row[i];
        if (row->term != made.term) continue;
        if (row->asked == made.asked && row->atoms == made.atoms && row->binders == made.binders &&
            row->names == made.names && row->declarations == made.declarations) return;
        place[count++] = i;
    }
    if (count == ROWS_OF_A_TERM) i = place[notes->turn++ % ROWS_OF_A_TERM];
    else ++notes->used;
    notes->row[i] = made;
    notes->row = tc_moved(notes->row, notes->used, notes->rows, sizeof *notes->row);
}

/* The term around a field contains what the field contains. */
static void mark_around(FormationCheck *check, Formation *stack, size_t depth) {
    if (depth < 2) return;
    const Formation *field = &stack[depth - 1];
    Formation *around = &stack[depth - 2];
    around->atoms |= field->atoms;
    around->reduces |= field->reduces;
    around->names = with_names(check, around->names, field->names);
}

static TcTerm finish_field(FormationCheck *check, Formation *stack, size_t *depth, TcTerm question) {
    const Formation *field = &stack[*depth - 1];
    if (field->kept && check->remembers) remember_formed(check, field, question);
    mark_around(check, stack, *depth);
    return stack[--*depth].sort;
}

/* Whether a row answers for the field. Then it has all that a check of it
 * would give. */
static bool formed_before(FormationCheck *check, Formation *field, TcTerm question) {
    uint32_t range, slots;
    FormedRow row;
    if (!check->remembers || !tc_loose_indices(check->terms, field->value, &range, &slots)) return false;
    field->kept = !formed_row(check, field->value, field->asked, field->around, question, range, slots, &row);
    if (field->kept) return false;
    field->sort = row.sort;
    field->names = row.names;
    field->atoms = row.atoms != 0;
    field->reduces = row.reduces;
    return true;
}

enum { SMALL_STACK = 16 };

static bool push_field(Formation **stack, Formation *small, size_t *depth, size_t *capacity, Formation field) {
    if (*depth == *capacity) {
        if (*capacity > SIZE_MAX / 2 / sizeof **stack) return false;
        Formation *grown = realloc(*stack == small ? NULL : *stack, 2 * *capacity * sizeof *grown);
        if (!grown) return false;
        if (*stack == small) memcpy(grown, small, *depth * sizeof *grown);
        *stack = grown;
        *capacity *= 2;
    }
    field.asked = field.sort;
    field.inside = field.around;
    (*stack)[(*depth)++] = field;
    return true;
}

/* A name of the scope that also has a sort without the scope hides that
 * sort, and it can stand in a term that was checked elsewhere. The names of
 * opened binders do not: a name form is remembered with its sort, and a
 * private symbol has no sort of its own. */
static bool hides_declaration(TcTerms *terms, const ProgramView *program, TcOpenScope scope) {
    uint64_t nothing = 0; /* a name has no fields that a sort could depend on */
    for (size_t i = 0; i < scope.count; ++i)
        if (tc_binder_tag(terms, scope.name[i].name) != TC_BINDER_NAME &&
            tc_formation_sort(terms, program, scope.name[i].name, NULL, 0, &nothing)) return true;
    return false;
}

static TcDecision record_open_name(TcTerms *terms, TcInferredScope *scope, TcTerm name, TcTerm sort) {
    int64_t number;
    if (!name_number(terms, name, &number)) return TC_DECIDED_DECLINED;
    size_t at = inferred_place(terms, scope, number);
    if (at < scope->count && scope->entry[at].name == name)
        return tc_same_sort(terms, scope->entry[at].sort, sort) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    if (scope->count == scope->capacity) {
        if (scope->capacity > SIZE_MAX / 2 / sizeof(*scope->entry)) return TC_DECIDED_NO_MEMORY;
        size_t capacity = scope->capacity ? 2 * scope->capacity : 8;
        TcSortEntry *grown = tc_memory(scope->entry, capacity, sizeof(*grown));
        if (!grown) return TC_DECIDED_NO_MEMORY;
        scope->entry = grown;
        scope->capacity = capacity;
    }
    memmove(scope->entry + at + 1, scope->entry + at, (scope->count - at) * sizeof(*scope->entry));
    scope->entry[at] = (TcSortEntry){name, sort};
    ++scope->count;
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_record_name(TcTerms *terms, TcInferredScope *scope, TcTerm name, TcTerm sort) {
    TcTerm known = tc_name_sort(terms, scope, name), form = tc_sort_form(terms, sort);
    if (!form) return TC_DECIDED_NO_MEMORY;
    if (!known) return record_open_name(terms, scope, name, form);
    return tc_same_sort(terms, known, form) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

/* The sort that a term has is the one that is expected. Without an expected
 * sort the occurrence is asked for its declared one. */
static TcDecision formed_sort(TcTerms *terms, TcBinder **binder, Formation *frame, TcTerm found, uint64_t *remaining) {
    if (!found) return TC_DECIDED_DECLINED;
    if (frame->sort == found) return TC_DECIDED_ADMITTED;
    TcDecision status = tc_computed_sort(terms, binder, &found, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!frame->sort) frame->sort = found;
    return frame->sort == found ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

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

/* The sort of the terms of a constructor without a field, or with one field of the same sort. Zero for another one. */
static TcTerm digit_sort(const TcTerms *terms, const ProgramView *program, TcTerm head, bool field) {
    const TcConstructor *constructor = tc_constructor(program, head);
    TcTerm sort = constructor ? constructor->type : 0, domain = 0, abstraction;
    if (constructor && constructor->dependent) {
        if (field && !tc_telescope_field(terms, sort, &domain, &abstraction)) return 0;
        sort = tc_telescope_result(terms, field ? tc_item(terms, abstraction, 1) : sort);
    } else if (sort && field) {
        const TcContextPort *half = tc_port(program, head, 0, true);
        domain = half && !half->body ? half->sort : 0;
    }
    return !field || domain == sort ? sort : 0;
}

TcTerm tc_digits_sort(const TcTerms *terms, const ProgramView *program) {
    TcTerm digit[3];
    if (!tc_digits_constructors(terms, digit) || tc_kind(terms, digit[0]) == TC_STRING) return 0;
    if (tc_arity(terms, digit[0])) digit[0] = tc_item(terms, digit[0], 0);
    TcTerm sort = 0;
    for (uint32_t i = 0; i < 3; ++i) {
        TcTerm its = digit_sort(terms, program, digit[i], i);
        if (!its || (sort && its != sort) ||
            tc_collection_law(program->collection, program->collections, digit[i]) ||
            tc_builtin_collection_kind(terms, digit[i]) != TC_NOT_COLLECTION) return 0;
        sort = its;
        for (uint32_t j = tc_last_port(program, digit[i]); j; j = program->port_link[j - 1]) {
            const TcContextPort *port = &program->port[j - 1];
            if (port->equational && port->head == digit[i] && port->port != UINT32_MAX && port->port >= (i ? 1u : 0u))
                return 0;
        }
    }
    return sort;
}

/* The same for this number. Zero as well if a name that is opened here stands in it. Then it is checked digit by digit. */
static __attribute__((noinline)) TcTerm number_sort(const TcTerms *terms, const ProgramView *program, TcTerm number, TcOpenScope scope, TcTerm local) {
    if (local && tc_digits_hold(terms, number, local)) return 0;
    for (size_t i = 0; i < scope.count; ++i)
        if (tc_digits_hold(terms, number, scope.name[i].name)) return 0;
    return tc_digits_sort(terms, program);
}

/* Check the fields as well as the result sort. A binder retains its domain
 * until its body has been checked. An application learns the function's
 * type first, then instantiates its codomain at each checked argument. */
static TcDecision operand_domain(TcTerms *terms, const ProgramView *program, TcBinder *binder,
                                 TcTerm spine, TcTerm target, TcTerm *domain, uint64_t *remaining);

/* An open function applied to bound variables gets the domains from
 * their binding sites. It still has to agree with every other use.
 * The ordinary application case checks the spine at that type. */
static TcTerm proposed_function(FormationCheck *check, const Formation *frame, uint64_t *remaining) {
    TcTerms *terms = check->terms;
    TcTerm function = tc_item(terms, frame->value, 1);
    TcTerm known = tc_memo_get(check->absent->unknowns, function);
    if (known) return known;
    TcTerm type = frame->sort;
    if (!type || !tc_indices_within(terms, type, 0)) return 0;
    for (uint32_t j = frame->length; j > 2;) {
        if (!*remaining) return 0;
        --*remaining;
        TcTerm operand = tc_item(terms, frame->value, --j);
        if (tc_binder_tag(terms, operand) != TC_BINDER_INDEX) return 0;
        uint64_t rank = (uint64_t)tc_value(terms, tc_item(terms, operand, 1));
        uint32_t binder = frame->around;
        for (uint64_t i = 0; binder && i < rank; ++i) binder = check->notes->binders.pair[binder].first;
        if (!binder) return 0;
        TcTerm domain = check->notes->binders.pair[binder].second;
        if (!tc_indices_within(terms, domain, 0)) return 0;
        TcTerm fields[] = {tc_symbol(terms, "Arrow", 5), domain, type};
        type = fields[0] ? tc_expression(terms, fields, 3) : 0;
        if (!type) return 0;
    }
    return type;
}

static TcDecision materialize_app_place(TcTerms *terms, TcBinder **binder, Formation *frame,
                                        TcTerm expected, uint64_t *remaining) {
    if (!frame->app_count) return TC_DECIDED_ADMITTED;
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return TC_DECIDED_NO_MEMORY;
    TcTerm body = tc_binder_readback_fields(*binder, frame->element, frame->value,
                                            frame->app_from, frame->app_count, expected);
    if (!body) return TC_DECIDED_NO_MEMORY;
    frame->element = body;
    frame->app_count = 0;
    frame->app_from = frame->next;
    if (expected && body == expected) return TC_DECIDED_ADMITTED;
    return tc_computed_sort(terms, binder, &frame->element, remaining);
}

/* Check a bound-variable child directly against a delayed domain place without
 * allocating either the shifted binder sort or the instantiated domain. */
static bool try_index_at_place(TcTerms *terms, const FormationNotes *notes, TcBinder **binder,
                               const Formation *frame, TcTerm child, TcTerm dom,
                               uint32_t first, uint32_t count, const Absent *absent,
                               uint64_t *remaining) {
    if (!*remaining || !dom || absent->parameters || absent->local || absent->unknowns)
        return false;
    if ((tc_node_fast(terms, dom)->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) != TC_INFO_KNOWN)
        return false;
    if (tc_binder_tag(terms, child) != TC_BINDER_INDEX || tc_arity(terms, child) != 2)
        return false;
    TcTerm index = tc_item(terms, child, 1);
    if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0)
        return false;
    uint64_t rank = (uint64_t)tc_value(terms, index);
    if (rank >= UINT32_MAX || count > 64) return false;
    uint32_t b = frame->inside;
    for (uint64_t i = 0; b && i < rank; ++i) b = notes->binders.pair[b].first;
    if (!b) return false;
    TcTerm known = notes->binders.pair[b].second;
    if (!known) return false;
    TcTerm local_args[64];
    uint32_t d_range = 0, d_slots = 0;
    bool dom_open = count > 0 && (!tc_loose_indices(terms, dom, &d_range, &d_slots) || d_range > 0);
    for (uint32_t j = 0; j < count; ++j) {
        TcTerm arg = tc_item(terms, frame->value, first + j);
        if (dom_open) {
            uint32_t slot = count - 1u - j;
            bool slot_used = !d_range || (slot < d_range && ((d_slots >> (slot & 31u)) & 1u) != 0u);
            if (slot_used &&
                (tc_node_fast(terms, arg)->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) != TC_INFO_KNOWN)
                return false;
        }
        local_args[j] = arg;
    }
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return false;
    TcBinderPlace var_place = {known, NULL, 0, 0, (uint32_t)rank + 1u};
    TcBinderPlace dom_place = {dom, count ? local_args : NULL, count, 0, 0};
    if (!tc_binder_places_agree_live(*binder, var_place, dom_place)) return false;
    --*remaining;
    return true;
}

static TcDecision inspect_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                                    TcTerm sort, TcOpenScope scope, TcInferredScope *infer,
                                    Absent absent, uint64_t *remaining) {
    /* At an applied lambda the state has no declared result head yet.
     * Its body synthesizes the sort after checking the first argument. */
    if (!value || (!absent.unknowns && !tc_ground(terms, value))) return TC_DECIDED_INTERRUPTED;
    if (!sort && !(absent.reduces && tc_binder_tag(terms, value) == TC_BINDER_APPLY))
        return TC_DECIDED_INTERRUPTED;
    TcTerm *shared = program->atoms && program->atoms->question == program ? program->atoms->atoms : NULL;
    TcTerm constants = shared ? *shared : 0;
    FormationNotes *notes = formation_notes(terms);
    if (!notes) return TC_DECIDED_NO_MEMORY;
    /* A caller has the sort as it is written, or an instance of the
     * annotation of a rule. Literals and declared results compare by number. */
    TcBinder *substitute = NULL;
    TcDecision status = sort ? tc_computed_sort(terms, &substitute, &sort, remaining) : TC_DECIDED_ADMITTED;
    if (status != TC_DECIDED_ADMITTED) {
        tc_binder_free(substitute);
        return status;
    }
    /* Whether a free atom occurs is more than the formation of a term. */
    FormationCheck check = {.terms = terms, .program = program, .scope = scope, .infer = infer, .absent = &absent,
                            .notes = notes, .remembers = !absent.unknowns && program->declarations && !absent.atom &&
                                !hides_declaration(terms, program, scope)};
    const bool keeps = check.remembers;
    FormationUnits units = {0};
    if (keeps) units = begin_units(notes, remaining);
    Formation small[SMALL_STACK], *stack = small;
    size_t capacity = SMALL_STACK, depth = 1;
    stack[0] = (Formation){.value = value, .sort = sort, .asked = sort};
    TcTerm result = 0;
    while (depth) {
        Formation *frame = &stack[depth - 1];
        if (!frame->next) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            /* An open result field constrains the variable. It does not
             * discharge the other fields or enter the closed-value cache. */
            if (absent.unknowns && tc_kind(terms, frame->value) == TC_UNKNOWN) {
                if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                TcTerm prior = tc_memo_get(absent.unknowns, frame->value);
                if (prior && !tc_same_sort(terms, prior, frame->sort)) {
                    status = TC_DECIDED_DECLINED;
                    break;
                }
                if (!prior && !tc_memo_put(absent.unknowns, frame->value, frame->sort)) {
                    status = TC_DECIDED_NO_MEMORY;
                    break;
                }
                result = finish_field(&check, stack, &depth, 0);
                continue;
            }
            /* A name or an index costs no more than the look for its row. */
            TcBinderTag binding = tc_binder_tag(terms, frame->value);
            if (binding != TC_BINDER_NAME && binding != TC_BINDER_INDEX && formed_before(&check, frame, constants)) {
                if (frame->reduces && absent.reduces) *absent.reduces = true;
                result = finish_field(&check, stack, &depth, 0);
                continue;
            }
            frame->length = tc_arity(terms, frame->value);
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
                absent.found = true;
                status = TC_DECIDED_DECLINED;
                break;
            }
            TcTerm digits = tc_is_number(terms, frame->value) ? number_sort(terms, program, frame->value, scope, absent.local) : 0;
            if (digits) {
                status = formed_sort(terms, &substitute, frame, digits, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                continue;
            }
            if (binding == TC_BINDER_NAME) {
                TcTerm known = name_sort(terms, scope, infer, frame->value);
                if (infer && !known) {
                    if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                    /* The name comes from outside of the binders around this
                     * place, and what they bind does not occur in its sort. */
                    known = frame->sort;
                    status = tc_indices_within(terms, known, 0) ?
                        record_open_name(terms, infer, frame->value, known) : TC_DECIDED_DECLINED;
                } else status = formed_sort(terms, &substitute, frame, known, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                frame->names = one_name(&check, frame->value, known);
                result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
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
                uint32_t binder = frame->around;
                for (uint64_t i = 0; binder && i < rank; ++i) binder = notes->binders.pair[binder].first;
                TcTerm known = binder ? notes->binders.pair[binder].second : 0;
                if (known && rank < UINT32_MAX) {
                    if (frame->sort) {
                        if (known == frame->sort &&
                            (tc_node_fast(terms, known)->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN &&
                            !tc_node_fast(terms, known)->loose) {
                            result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                            continue;
                        }
                        if (!substitute) substitute = tc_binder_new(terms);
                        if (!substitute) { status = TC_DECIDED_NO_MEMORY; break; }
                        if (tc_binder_places_agree_live(substitute,
                                                        (TcBinderPlace){known, NULL, 0, 0, (uint32_t)rank + 1u},
                                                        (TcBinderPlace){frame->sort, NULL, 0, 0, 0})) {
                            result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                            continue;
                        }
                    }
                    known = weaken_sort(terms, &substitute, known, (uint32_t)rank + 1);
                    if (!known) { status = TC_DECIDED_NO_MEMORY; break; }
                }
                status = formed_sort(terms, &substitute, frame, known, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                continue;
            }
            if (tc_form_head(terms, frame->value, "@bind")) {
                status = tc_block_type(terms, frame->sort, frame->value, &frame->element, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                frame->next = 2;
            } else if (binding == TC_BINDER_LAMBDA) {
                if (frame->length != 2) { status = TC_DECIDED_DECLINED; break; }
                if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                TcTerm domain;
                status = tc_function_scope(terms, &substitute, frame->sort, 0, &domain, &frame->element, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                frame->inside = pair_number(&notes->binders, frame->around, domain);
                if (!frame->inside) { status = TC_DECIDED_NO_MEMORY; break; }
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
                    frame->replaced = true;
                    if (!push_field(&stack, small, &depth, &capacity,
                                    (Formation){.value = flat, .sort = frame->sort, .around = frame->around,
                                                .covered = frame->covered})) {
                        status = TC_DECIDED_NO_MEMORY;
                        break;
                    }
                    continue;
                }
                if (frame->length > 2 && tc_binder_tag(terms, function) == TC_BINDER_LAMBDA) {
                    if (tc_length(terms, function) != 2) { status = TC_DECIDED_DECLINED; break; }
                    frame->redex = true;
                    frame->next = 2;
                    if (absent.reduces) *absent.reduces = true;
                } else frame->application = true;
            } else {
                if (!frame->length && program->object_signature) {
                    TcTerm literal = tc_literal_sort(terms, program, frame->value, frame->sort);
                    if (!literal && !frame->sort && tc_literal_class(terms, frame->value)) {
                        status = TC_DECIDED_INTERRUPTED;
                        break;
                    }
                    if (literal) {
                        frame->sort = literal;
                        result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                        continue;
                    }
                }
                const TcConstructor *constructor = tc_constructor(program, frame->head);
                if (constructor && !frame->length && tc_kind(terms, frame->head) == TC_STRING) {
                    TcTerm universe = tc_sort_universe(terms, program);
                    TcTerm result_sort = constructor->dependent ?
                        tc_telescope_result(terms, constructor->type) : constructor->type;
                    if (!universe || result_sort != universe) {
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
                    frame->delayed = constructor->fields >= 2 &&
                        visible_telescope(terms, frame->telescope, frame->value, constructor->fields);
                } else {
                    TcTerm known = tc_formation_sort(terms, program, frame->value, scope.name, scope.count, remaining);
                    if (!known) {
                        /* A closed signature settles undeclared rigid heads.
                         * An unknown or an ambiguous literal still needs context. */
                        TcKind k = tc_kind(terms, frame->head);
                        bool rigid = k == TC_STRING || k == TC_SYMBOL || k == TC_INTEGER || k == TC_BIG_INTEGER;
                        status = program->object_signature && !constructor && rigid &&
                            (frame->length || frame->sort) ? TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
                        break;
                    }
                    status = formed_sort(terms, &substitute, frame, known, remaining);
                    if (status != TC_DECIDED_ADMITTED) break;
                    TcTerm opened = opened_sort(scope.name, scope.count, frame->value);
                    if (opened) frame->names = one_name(&check, frame->value, opened);
                    if (free_sort(terms, frame->value, frame->head)) {
                        notes->met_atoms = true;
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
                        frame->atoms = true;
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
                                absent.found = true;
                                status = TC_DECIDED_DECLINED;
                                break;
                            }
                        }
                        result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
                        continue;
                    }
                    frame->element = tc_element_sort(terms, program, frame->head);
                    if (frame->element) {
                        status = tc_computed_sort(terms, &substitute, &frame->element, remaining);
                        if (status != TC_DECIDED_ADMITTED) break;
                    } else {
                        uint32_t fields = frame->length ? frame->length - 1 : 0;
                        for (uint32_t i = tc_last_port(program, frame->head); i; i = program->port_link[i - 1]) {
                            TcContextPort field = program->port[i - 1];
                            if (field.equational && field.head == frame->head &&
                                field.port != UINT32_MAX && field.port >= fields) status = TC_DECIDED_DECLINED;
                        }
                        if (status != TC_DECIDED_ADMITTED) break;
                    }
                }
            }
        }
        if (frame->replaced) {
            if (!frame->sort) frame->sort = result;
            result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
            continue;
        }
        if (frame->redex && frame->next == 3) {
            TcTerm function = tc_item(terms, frame->value, 1);
            TcTerm operand = tc_item(terms, frame->value, 2);
            if (!substitute) substitute = tc_binder_new(terms);
            TcTerm body = substitute ?
                tc_binder_substitute(substitute, tc_item(terms, function, 1), operand) : 0;
            if (body) body = tc_binder_append(substitute, body, frame->value, 3);
            if (!body) { status = TC_DECIDED_NO_MEMORY; break; }
            /* What the operand contains is in this term, also when the
             * body drops it. */
            frame->reduces = true;
            frame->redex = false;
            frame->replaced = true;
            if (!push_field(&stack, small, &depth, &capacity,
                            (Formation){.value = body, .sort = frame->sort, .around = frame->around,
                                        .covered = frame->covered})) {
                status = TC_DECIDED_NO_MEMORY;
                break;
            }
            continue;
        }
        /* The function has its sort, and then each argument is checked at the
         * domain before the range is read at it. Visible Pi spines stay delayed
         * as a TcBinderPlace slice of frame->value until a concrete sort is needed. */
        if (frame->application && frame->next == 2) {
            frame->element = result;
            frame->app_from = 2;
            frame->app_count = 0;
        }
        if (frame->application && frame->next > 2) {
            uint32_t prev = frame->next - 1;
            TcTerm arg = tc_item(terms, frame->value, prev), dom, abs;
            bool delay_ok = false;
            if (frame->app_from + frame->app_count == prev &&
                tc_telescope_field(terms, frame->element, &dom, &abs) &&
                !(tc_node_fast(terms, frame->element)->binder_flags & TC_INFO_HAS_APPLICATION) &&
                tc_binder_prefix_argument(terms, arg)) {
                TcTerm body = tc_item(terms, abs, 1);
                bool arg_pure = (tc_node_fast(terms, arg)->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) == TC_INFO_KNOWN;
                if (arg_pure) {
                    delay_ok = true;
                } else {
                    /* Preserve immediate tc_computed_sort work when a closed reducible argument
                     * is actually referenced by slot 0 of the Pi body; irrelevant slots stay delayed. */
                    uint32_t b_range = 0, b_slots = 0;
                    if (tc_loose_indices(terms, body, &b_range, &b_slots) &&
                        (!b_range || (b_slots & 1u) == 0u))
                        delay_ok = true;
                }
                if (delay_ok) {
                    frame->element = body;
                    ++frame->app_count;
                }
            }
            if (delay_ok) {
                /* Delayed into frame->app_count. */
            } else if (!frame->app_count &&
                       arrow_sort(terms, frame->element, &dom, &abs) &&
                       !tc_variadic_arrow(terms, frame->element)) {
                frame->element = abs;
                frame->app_from = frame->next;
            } else {
                status = materialize_app_place(terms, &substitute, frame, 0, remaining);
                if (status == TC_DECIDED_ADMITTED)
                    status = tc_function_scope(terms, &substitute, frame->element, arg,
                                               &dom, &frame->element, remaining);
                frame->app_from = frame->next;
                if (status != TC_DECIDED_ADMITTED) break;
            }
        }
        if (frame->next >= frame->length) {
            TcTerm result_sort = frame->telescope ? tc_telescope_result(terms, frame->telescope) : 0;
            if (frame->delayed) {
                status = telescope_image(terms, &substitute, result_sort, frame->value,
                                          frame->length-1, frame->sort, &result_sort, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if (frame->application && frame->app_count) {
                status = materialize_app_place(terms, &substitute, frame, frame->sort, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if (frame->telescope || frame->application)
                status = formed_sort(terms, &substitute, frame, frame->telescope ? result_sort : frame->element, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            result = finish_field(&check, stack, &depth, absent.closed ? constants : 0);
            continue;
        }
        uint32_t item = frame->next++;
        TcTerm child = tc_item(terms, frame->value, item), child_sort = frame->element;
        /* The rest of a collection can be unknown. Its sort is that of
         * the residual carrier, never that of a member. */
        if (child_sort && !frame->application && !frame->telescope &&
            tc_arity(terms, child) == 2 && tc_form_head(terms, child, "@rest") &&
            tc_unknown_value(terms, program, tc_item(terms, child, 1))) {
            const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections,
                                                           frame->head);
            if (!law && !tc_builtin_collection_kind(terms, frame->head)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            child = tc_item(terms, child, 1);
            child_sort = law ? law->rest : frame->head;
            /* Another question can have no such parameter. */
            if (!names_collection(terms, applied_free_name(terms, child)))
                for (size_t i = 0; i < depth; ++i) stack[i].kept = false;
        }
        bool scalar = frame->redex && program->object_signature && tc_literal_class(terms, child);
        if (frame->redex && (scalar || tc_binder_tag(terms, child) == TC_BINDER_LAMBDA)) {
            /* An abstraction or overloaded literal can check against
             * a domain determined by its uses in the function body. */
            if (!substitute) substitute = tc_binder_new(terms);
            if (!substitute) { status = TC_DECIDED_NO_MEMORY; break; }
            status = operand_domain(terms, program, substitute, frame->value, frame->sort, &child_sort, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            /* A discarded argument still requires a formation. No
             * particular typing of the unused value is observable. */
            if (scalar && !child_sort)
                child_sort = literal_at_sort(terms, program, child, 0, false);
        } else if (frame->application) {
            if (item == 1) child_sort = absent.unknowns && tc_kind(terms, child) == TC_UNKNOWN ?
                proposed_function(&check, frame, remaining) : 0;
            else if (frame->app_count) {
                TcTerm dom, abs;
                if (tc_telescope_field(terms, frame->element, &dom, &abs) ||
                    (arrow_sort(terms, frame->element, &dom, &abs) && !tc_variadic_arrow(terms, frame->element))) {
                    if (try_index_at_place(terms, notes, &substitute, frame, child, dom,
                                           frame->app_from, frame->app_count, &absent, remaining))
                        continue;
                    if (!substitute) substitute = tc_binder_new(terms);
                    if (!substitute) { status = TC_DECIDED_NO_MEMORY; break; }
                    child_sort = tc_binder_readback_fields(substitute, dom, frame->value,
                                                           frame->app_from, frame->app_count, 0);
                    status = child_sort ? tc_computed_sort(terms, &substitute, &child_sort, remaining) : TC_DECIDED_NO_MEMORY;
                } else {
                    status = materialize_app_place(terms, &substitute, frame, 0, remaining);
                    if (status == TC_DECIDED_ADMITTED)
                        status = function_domain(terms, frame->element, &child_sort);
                }
            } else status = function_domain(terms, frame->element, &child_sort);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (frame->delayed) {
            TcTerm abstraction, domain;
            if (!tc_telescope_field(terms, frame->telescope, &domain, &abstraction)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            frame->telescope = tc_item(terms, abstraction, 1);
            if (try_index_at_place(terms, notes, &substitute, frame, child, domain,
                                   1, item - 1, &absent, remaining))
                continue;
            status = telescope_image(terms, &substitute, domain, frame->value,
                                     item-1, 0, &child_sort, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (frame->telescope) {
            status = telescope_apply(terms, &substitute, &frame->telescope, child, &child_sort);
            if (status == TC_DECIDED_ADMITTED) status = tc_computed_sort(terms, &substitute, &child_sort, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (!frame->redex && !child_sort) {
            const TcContextPort *field = tc_port(program, frame->head, item - 1, true);
            if (!field || !field->sort) {
                status = !field && program->object_signature && tc_kind(terms, frame->head) == TC_STRING ?
                    TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
                break;
            }
            if (field->body && !(absent.unknowns && tc_kind(terms, child) == TC_UNKNOWN) &&
                tc_binder_tag(terms, child) != TC_BINDER_APPLY &&
                (tc_variadic_arrow(terms, field->sort)
                                ? !tc_form_head(terms, child, "@bind")
                                : tc_binder_tag(terms, child) != TC_BINDER_LAMBDA)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            child_sort = field->sort;
        }
        if (!push_field(&stack, small, &depth, &capacity,
                        (Formation){.value = child, .sort = child_sort, .around = frame->inside,
                                    .covered = frame->covered})) {
            status = TC_DECIDED_NO_MEMORY;
            break;
        }
    }
    if (keeps) end_units(notes, &units, 1, remaining);
    tc_binder_free(substitute);
    if (stack != small) free(stack);
    /* A sort with a variable is compared as it is written. A term that has not
     * that sort can still have it at some value of the variable. */
    if (status == TC_DECIDED_DECLINED && sort && !tc_ground(terms, sort) && !absent.found) return TC_DECIDED_INTERRUPTED;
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

static TcTerm call_operand(TcTerms *terms, TcTerm call, uint32_t position, uint32_t binders) {
    TcTerm field = tc_item(terms, call, position);
    while (field && binders--) field = tc_binding_form(terms, TC_BINDER_LAMBDA, &field, 1);
    return field;
}

/* A dependent port closes its domain over the preceding operands in
 * call order. Read the actual prefix without running the relation. Lifting
 * a rule under @scope puts Arrow outside these closures. An earlier
 * operand may mention the surrounding binders, so close the resulting
 * range with Pi before checking the similarly lifted value. */
static TcDecision call_domain(TcTerms *terms, TcTerm call, uint32_t previous,
                              uint32_t binders, TcTerm *sort, uint64_t *remaining) {
    TcTerm body = *sort, domain;
    for (uint32_t i = 0; i < binders; ++i)
        if (!arrow_sort(terms, body, &domain, &body)) return TC_DECIDED_ADMITTED;
    if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA) return TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < previous; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_arity(terms, body) != 2)
            return TC_DECIDED_DECLINED;
        body = tc_item(terms, body, 1);
    }
    if (tc_binder_tag(terms, body) == TC_BINDER_LAMBDA) return TC_DECIDED_DECLINED;
    TcBinder *binder = NULL;
    TcDecision status = telescope_image(terms, &binder, body, call, previous, 0, &body, remaining);
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (binders) {
        TcTerm *domains = tc_memory(NULL, binders, sizeof(*domains));
        if (!domains) return TC_DECIDED_NO_MEMORY;
        TcTerm outer = *sort, pi = tc_symbol(terms, "Pi", 2);
        for (uint32_t i = 0; i < binders; ++i)
            arrow_sort(terms, outer, &domains[i], &outer);
        for (uint32_t i = binders; i && body; --i) {
            TcTerm range = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
            TcTerm pair[] = {pi, domains[i-1], range};
            body = range && pi ? tc_expression(terms, pair, 3) : 0;
        }
        free(domains);
        if (!body) return TC_DECIDED_NO_MEMORY;
    }
    *sort = body;
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_call_compatible(TcTerms *terms, const ProgramView *program, TcTerm call,
                              TcTerm inputs, TcTerm outputs, uint32_t binders, uint64_t *remaining) {
    uint32_t in = tc_arity(terms, inputs), out = tc_arity(terms, outputs);
    if (!in || !out || tc_arity(terms, call) != (uint64_t)in + out - 1) return TC_DECIDED_DECLINED;
    for (uint32_t j = 1; j < in; ++j) {
        TcTerm value = call_operand(terms, call, j, binders);
        if (!value) return TC_DECIDED_NO_MEMORY;
        if (!tc_ground(terms, value)) return TC_DECIDED_DECLINED;
        TcTerm sort = tc_item(terms, inputs, j);
        TcDecision status = call_domain(terms, call, j - 1, binders, &sort, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
        status = tc_formed_at(terms, program, value, sort, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    TcTermMemo unknowns = {0};
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t j = 1; j < out && status == TC_DECIDED_ADMITTED; ++j) {
        TcTerm value = call_operand(terms, call, in + j - 1, binders), sort = tc_item(terms, outputs, j);
        if (!value) { status = TC_DECIDED_NO_MEMORY; break; }
        status = call_domain(terms, call, in + j - 2, binders, &sort, remaining);
        if (status != TC_DECIDED_ADMITTED) break;
        status = tc_ground(terms, value) ? tc_formed_at(terms, program, value, sort, remaining) :
            inspect_formation(terms, program, value, sort, (TcOpenScope){0}, NULL,
                              (Absent){.unknowns = &unknowns}, remaining);
    }
    free(unknowns.slots);
    return status;
}

typedef struct { const TcTerm *arguments; TcTerm omitted; } EarlierArguments;

static TcTerm earlier_argument(const void *view, uint32_t position) {
    const EarlierArguments *row = view;
    TcTerm value = row->arguments[position];
    return value ? value : row->omitted;
}

static TcDecision telescope_arguments(TcTerms *terms, TcBinder **binder, TcTerm *body,
                                      const TcTerm *arguments, uint32_t count, TcTerm omitted) {
    if (!count) return TC_DECIDED_ADMITTED;
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return TC_DECIDED_NO_MEMORY;
    EarlierArguments row = {arguments, omitted};
    *body = tc_binder_readback_projection(*binder, *body, count, earlier_argument, &row);
    return *body ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* Follow the written products while the supplied arguments cannot
 * change a binder. Charge and check each port in order. At the first
 * other argument or shape, open the pending prefix before continuing
 * with the same unary substitution as for a short telescope. */
static TcDecision telescope_prefix(TcTerms *terms, const ProgramView *program, TcTerm type,
                                     const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                                     TcTerm *next, uint64_t *remaining) {
    TcBinder *binder = NULL;
    TcTerm omitted = 0;
    bool delayed = count >= 2 && *remaining && tc_binder_prefix_argument(terms, type);
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < count && status == TC_DECIDED_ADMITTED; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm value = arguments[i], domain;
        if (!value && !omitted) omitted = tc_unknown(terms, 0);
        if (!value && !omitted) { status = TC_DECIDED_NO_MEMORY; break; }
        TcTerm supplied = value ? value : omitted, abstraction;
        if (delayed && tc_binder_prefix_argument(terms, supplied) &&
            tc_telescope_field(terms, type, &domain, &abstraction)) {
            type = tc_item(terms, abstraction, 1);
            if (program && value) {
                status = telescope_arguments(terms, &binder, &domain, arguments, i, omitted);
                if (status == TC_DECIDED_ADMITTED) domain = tc_sort_value(terms, domain);
            }
        } else {
            if (delayed) {
                status = telescope_arguments(terms, &binder, &type, arguments, i, omitted);
                if (status != TC_DECIDED_ADMITTED) break;
                delayed = false;
            }
            status = telescope_apply(terms, &binder, &type, supplied, &domain);
        }
        if (status != TC_DECIDED_ADMITTED || !program || !value) continue;
        /* What a missing value leaves open can go when the sort is computed. */
        status = tc_computed_sort(terms, &binder, &domain, remaining);
        if (status == TC_DECIDED_ADMITTED && (!omitted || tc_ground(terms, domain)))
            status = tc_infer_formation(terms, program, value, domain, scope, remaining);
    }
    if (delayed && status == TC_DECIDED_ADMITTED)
        status = telescope_arguments(terms, &binder, &type, arguments, count, omitted);
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm abstraction;
        if (!next) status = tc_telescope_result(terms, type) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
        else if (!tc_telescope_field(terms, type, next, &abstraction)) status = TC_DECIDED_DECLINED;
        else status = tc_computed_sort(terms, &binder, next, remaining);
        if (next && status == TC_DECIDED_ADMITTED && omitted && !tc_ground(terms, *next)) *next = 0;
    }
    tc_binder_free(binder);
    return status;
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
    uint32_t depth;   /* of the terms being checked, up to TC_RULE_DEPTH */
    TcDecision status;
    uint64_t *remaining; /* for sorts that have to be computed */
} TemplateCheck;

static TcTerm variable_sort(const TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port) {
    for (size_t i = 0; i < check->count; ++i)
        if (check->sort[i].variable == variable && check->sort[i].arguments == arguments &&
            check->sort[i].port == port) return check->sort[i].sort;
    return 0;
}

static void constrain_sort(TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port, TcTerm sort) {
    if (!sort || check->status != TC_DECIDED_ADMITTED) return;
    check->status = tc_computed_sort(check->terms, &check->binder, &sort, check->remaining);
    if (check->status != TC_DECIDED_ADMITTED) return;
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
    if (check->status == TC_DECIDED_ADMITTED)
        check->status = tc_computed_sort(check->terms, &check->binder, &left, check->remaining);
    if (check->status == TC_DECIDED_ADMITTED)
        check->status = tc_computed_sort(check->terms, &check->binder, &right, check->remaining);
    if (check->status == TC_DECIDED_ADMITTED && left != right) check->status = TC_DECIDED_DECLINED;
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
    return tc_formation_sort(check->terms, check->program, term, NULL, 0, check->remaining);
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
    bool delayed = constructor->fields >= 2 && visible_telescope(terms, telescope, term, constructor->fields);
    for (uint32_t i = 0; i < constructor->fields && check->status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm value = tc_item(terms, term, i + 1), domain;
        if (delayed) {
            TcTerm abstraction;
            if (!tc_telescope_field(terms, telescope, &domain, &abstraction)) {
                check->status = TC_DECIDED_DECLINED;
                break;
            }
            telescope = tc_item(terms, abstraction, 1);
            check->status = telescope_readback(terms, &substitute, domain, term, i, 0, &domain);
        } else check->status = telescope_apply(terms, &substitute, &telescope, value, &domain);
        if (check->status == TC_DECIDED_ADMITTED)
            check_template(check, value, tc_sort_value(terms, domain), scope);
    }
    TcTerm result = tc_telescope_result(terms, telescope);
    if (delayed && check->status == TC_DECIDED_ADMITTED)
        check->status = telescope_readback(terms, &substitute, result, term, constructor->fields,
                                           !scope ? sort : 0, &result);
    tc_binder_free(substitute);
    if (check->status == TC_DECIDED_ADMITTED)
        compare_sorts(check, tc_sort_value(terms, result), sort, scope);
}

static void check_lambda_application(TemplateCheck *check, TcTerm application, uint32_t i, TcTerm function,
                                      TcTerm sort, const TemplateScope *scope, const TemplateScope *body_scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    uint32_t binders = i - 2;
    if (i == tc_arity(check->terms, application) || tc_binder_tag(check->terms, function) != TC_BINDER_LAMBDA) {
        check_template(check, function, i == tc_arity(check->terms, application) ? template_weaken(check, sort, binders) : 0,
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
    uint32_t count = tc_arity(terms, term) - 2;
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

static void check_term_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope) {
    const TcTerms *terms = check->terms;
    if (tc_kind(terms, term) == TC_LOCAL) {
        TcTerm instance = scope_instance(check, sort, scope);
        constrain_sort(check, term, 0, 0, substitute_scope(check, instance, NULL, 0));
        return;
    }
    uint32_t fields = tc_arity(terms, term);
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
                check->status = tc_function_scope(check->terms, &check->binder, type, argument, &domain, &type,
                                                  check->remaining);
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
        TcDecision status = tc_function_scope(check->terms, &check->binder, sort, 0, &domain, &range, check->remaining);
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
        if ((law || tc_builtin_collection_kind(terms, head)) && tc_arity(terms, child) == 2 &&
            tc_form_head(terms, child, "@rest")) {
            check_template(check, tc_item(terms, child, 1), law ? law->rest : (element ? head : 0), scope);
        } else {
            const TcContextPort *port = element ? NULL : tc_port(check->program, head, i - 1, true);
            check_template(check, child, port ? port->sort : element, scope);
        }
    }
}

/* A term that nests deeper than the check can follow is left undecided. */
static void check_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope) {
    if (check->status == TC_DECIDED_ADMITTED && sort)
        check->status = tc_computed_sort(check->terms, &check->binder, &sort, check->remaining);
    if (check->status != TC_DECIDED_ADMITTED) return;
    if (check->depth == TC_RULE_DEPTH) { check->status = TC_DECIDED_INTERRUPTED; return; }
    ++check->depth;
    check_term_template(check, term, sort, scope);
    --check->depth;
}

static TcDecision operand_domain(TcTerms *terms, const ProgramView *program, TcBinder *binder,
                                 TcTerm spine, TcTerm target, TcTerm *domain, uint64_t *remaining) {
    TcTerm variable = tc_local(terms, 0);
    TcTerm fn = tc_item(terms, spine, 1);
    TcTerm body = variable ? tc_binder_substitute(binder, tc_item(terms, fn, 1), variable) : 0;
    body = body ? tc_binder_append(binder, body, spine, 3) : 0;
    if (!body) return TC_DECIDED_NO_MEMORY;
    TemplateCheck check = {.terms = terms, .program = program, .operand = variable, .status = TC_DECIDED_ADMITTED,
                           .remaining = remaining};
    check_template(&check, body, target, NULL);
    *domain = variable_sort(&check, variable, 0, 0);
    tc_binder_free(check.binder);
    free(check.sort);
    return check.status;
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope);

static void check_scope_template(TemplateCheck *check, TcTerm sorts, uint32_t i, TcTerm body,
                                 const TemplateScope *scope) {
    if (i >= tc_arity(check->terms, sorts)) {
        check_premise_template(check, body, scope);
        return;
    }
    TemplateScope binder = {.outer = scope, .sort = tc_item(check->terms, sorts, i)};
    check_scope_template(check, sorts, i + 1, tc_item(check->terms, body, 1), &binder);
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    TcTerms *terms = check->terms;
    TcTerm annotation = tc_item(terms, goal, 1);
    if (tc_form_head(terms, goal, "scope")) {
        check_scope_template(check, annotation, 1, tc_item(terms, goal, 2), scope);
    } else if (tc_form_head(terms, goal, "each")) {
        check_template(check, tc_item(terms, goal, 2), annotation, scope);
        TemplateScope member = {.outer = scope, .sort = tc_item(terms, annotation, 1)};
        check_premise_template(check, tc_item(terms, tc_item(terms, goal, 3), 1), &member);
    } else if (tc_form_head(terms, goal, "when")) {
        for (uint32_t i = 1; i < tc_arity(terms, goal); ++i) check_premise_template(check, tc_item(terms, goal, i), scope);
    } else if (tc_transition_premise(terms, goal, NULL)) {
        TcTerm source, target;
        if (tc_decode_endpoint_sorts(terms, annotation, &source, &target)) {
            check_template(check, tc_item(terms, goal, 2), source, scope);
            check_template(check, tc_item(terms, goal, 3), target, scope);
        }
    } else if (tc_form_head(terms, goal, "relation")) {
        TcTerm sorts = tc_item(terms, goal, 2);
        for (uint32_t i = 3; i < tc_arity(terms, goal); ++i)
            check_template(check, tc_item(terms, goal, i), tc_item(terms, sorts, i - 2), scope);
    } else if (tc_form_head(terms, goal, "fresh") || tc_form_head(terms, goal, "fresh-literal")) {
        check_template(check, tc_item(terms, goal, 3), annotation, scope);
    } else if (tc_form_head(terms, goal, "inhabited") && tc_arity(terms, goal) == 3) {
        check_template(check, tc_item(terms, goal, 2), annotation, scope);
    }
}

/* A contextual variable uses the same argument telescope in every occurrence.
 * Check declarations before beta reduction can erase an ill-sorted argument.
 * An additional pass propagates sorts learned from later template sites. */
static TcDecision check_contextual_template(TcTerms *terms, const ProgramView *program, const TcStoredRule *rule) {
    if (rule->takes != 1 || rule->makes != 1 || rule->tells || rule->check_count) return TC_DECIDED_DECLINED;
    uint64_t steps = TC_WRITTEN_STEPS;
    TemplateCheck check = {.terms = terms, .program = program, .status = TC_DECIDED_ADMITTED, .remaining = &steps};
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
