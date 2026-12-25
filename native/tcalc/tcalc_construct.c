#include "tcalc_construct.h"
#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_lists.generated.h"

#include <stdlib.h>
#include <string.h>

/* A part of the sort in a declaration, below the fields before it, and what
 * stands at its place. Without this the fields that it shows are marked. */
typedef struct {
    TcTerm pattern, sort;
    uint32_t binders;
    bool sorts;   /* a sort stands here, and not a term */
} Comparison;

typedef struct {
    TcTerms *terms;
    TcTerm *value;   /* of each field, zero as long as nothing settles it */
    Comparison few[16], *open;
    size_t count, capacity;
    bool waits;      /* a function is applied here, whose value can still be missing */
} Fields;

static bool open_comparison(Fields *f, Comparison next) {
    if (f->count == f->capacity) {
        Comparison *grown = f->capacity > SIZE_MAX / 2 / sizeof(*grown) ? NULL :
            realloc(f->open == f->few ? NULL : f->open, 2 * f->capacity * sizeof(*grown));
        if (!grown) { f->terms->failed = true; return false; }
        if (f->open == f->few) memcpy(grown, f->few, sizeof f->few);
        f->open = grown;
        f->capacity *= 2;
    }
    f->open[f->count++] = next;
    return true;
}

/* The parts of these are sorts. The parts of any other sort are terms. */
static bool sort_former(const TcTerms *terms, TcTerm sort) {
    static const char *const formers[] = {"Arrow", "Pi", "Multi"};
    for (size_t i = 0; i < sizeof formers / sizeof *formers; ++i)
        if (tc_form_head(terms, sort, formers[i])) return true;
    return tc_builtin_collection_kind(terms, sort) != TC_NOT_COLLECTION;
}

static bool same_at(TcTerms *terms, const Comparison *at, TcTerm left) {
    return at->sorts ? tc_same_sort(terms, left, at->sort) : left == at->sort;
}

/* Whether SORT is an instance of the pattern, which stands below so many
 * fields. The fields that it shows get their values. */
static bool settle(Fields *f, uint32_t fields, TcTerm pattern, TcTerm sort) {
    TcTerms *terms = f->terms;
    bool same = open_comparison(f, (Comparison){pattern, sort, 0, true});
    while (same && f->count) {
        Comparison at = f->open[--f->count];
        if (!tc_has_binding(terms, at.pattern)) {
            same = !at.sort || same_at(terms, &at, at.pattern);
            continue;
        }
        TcBinderTag tag = tc_binder_tag(terms, at.pattern);
        if (tag == TC_BINDER_INDEX) {
            uint64_t index = (uint64_t)tc_value(terms, tc_item(terms, at.pattern, 1));
            if (index < at.binders) { same = !at.sort || at.sort == at.pattern; continue; }
            TcTerm *value = &f->value[fields - 1 - (index - at.binders)];
            if (!at.sort) *value = at.pattern;
            else if (*value) same = same_at(terms, &at, *value);
            else if (at.binders && !tc_indices_within(terms, at.sort, 0)) same = false;
            else {
                *value = at.sorts ? tc_sort_view(terms, at.sort, tc_unknown(terms, 0), TC_NULLARY_APPLIED) : at.sort;
                same = *value != 0;
            }
            continue;
        }
        if (tag != TC_SYNTAX && tag != TC_BINDER_LAMBDA) { f->waits = true; continue; }
        uint32_t length = tc_length(terms, at.pattern), below = at.binders + (tag == TC_BINDER_LAMBDA);
        same = !at.sort || tc_length(terms, at.sort) == length;
        bool sorts = at.sorts && (tag == TC_BINDER_LAMBDA || sort_former(terms, at.pattern));
        for (uint32_t i = length; same && i-- > 0;)
            same = open_comparison(f, (Comparison){tc_item(terms, at.pattern, i), at.sort ? tc_item(terms, at.sort, i) : 0,
                                                   below, sorts && i});
    }
    f->count = 0;
    return same;
}

/* A sort of the declaration at the values of the fields before it. If it is
 * not computed to the end, then it stands as far as the fields give it. */
static TcDecision instance(TcTerms *terms, TcTerm sort, TcTerm made, uint32_t fields, TcTerm *value,
                           uint64_t *remaining) {
    TcBinder *binder = NULL;
    *value = sort;
    if (tc_has_binding(terms, sort)) {
        binder = tc_binder_new(terms);
        *value = binder ? tc_binder_readback_fields(binder, sort, made, 1, fields, 0) : 0;
    }
    TcDecision status = tc_computed_sort(terms, &binder, value, remaining);
    tc_binder_free(binder);
    return status;
}

/* The same, where a field can be missing. */
static TcTerm known_instance(TcTerms *terms, TcTerm sort, TcTerm *item, uint32_t fields, uint64_t *remaining) {
    TcTerm missing = tc_symbol(terms, "_", 1), value = 0;
    for (uint32_t i = 1; i <= fields; ++i) if (!item[i]) item[i] = missing;
    TcTerm made = missing ? tc_expression(terms, item, fields + 1) : 0;
    if (made) instance(terms, sort, made, fields, &value, remaining);
    return value ? tc_sort_view(terms, value, 0, TC_NULLARY_APPLIED) : 0;
}

/* How many arguments a constructor with a plain sort for each of them has. */
static uint32_t plain_fields(const ProgramView *program, TcTerm head, uint32_t count) {
    uint32_t fields = 0;
    for (uint32_t i = tc_last_port(program, head); i; i = program->port_link[i - 1]) {
        const TcContextPort *port = &program->port[i - 1];
        if (port->head != head || !port->equational) continue;
        uint32_t least = port->port == UINT32_MAX ? count : port->port + 1;
        if (least > fields) fields = least;
    }
    return fields;
}

TcDecision tc_construct(TcTerms *terms, const ProgramView *program, const TcConstructor *constructor,
                        const TcSortEntry *parts, uint32_t count, TcTerm expected,
                        TcSortEntry *made, TcMisfit *misfit, uint64_t *remaining) {
    const uint32_t n = constructor->dependent ? constructor->fields : plain_fields(program, constructor->head, count);
    /* the declared sort of each field, the part that has to be compared again,
     * and the term */
    TcTerm few[48], *sorts = few;
    if (n >= 16) {
        sorts = malloc((3 * (size_t)n + 1) * sizeof(*sorts));
        if (!sorts) { terms->failed = true; return TC_DECIDED_NO_MEMORY; }
    }
    TcTerm *again = sorts + n, *item = again + n, telescope = constructor->type;
    memset(again, 0, (2 * (size_t)n + 1) * sizeof(*again));
    item[0] = constructor->head;
    Fields f = {.terms = terms, .value = item + 1};
    f.open = f.few;
    f.capacity = sizeof f.few / sizeof *f.few;
    *misfit = (TcMisfit){.parts = TC_NO_NUMBER};
    TcDecision status = TC_DECIDED_DECLINED;
    for (uint32_t i = 0; i < n; ++i) {
        TcTerm abstraction;
        if (!constructor->dependent) {
            const TcContextPort *port = tc_port(program, constructor->head, i, true);
            sorts[i] = port && !port->body ? port->sort : 0;
        } else if (tc_telescope_field(terms, telescope, &sorts[i], &abstraction)) telescope = tc_item(terms, abstraction, 1);
        else goto done;
    }
    TcTerm result = constructor->dependent ? tc_telescope_result(terms, telescope) : constructor->type;
    if (!result) goto done;
    uint32_t left = count;
    bool number = true, compared = false;
    if (expected && !settle(&f, n, result, expected)) {
        *misfit = (TcMisfit){.parts = TC_NO_NUMBER, .sort = expected, .wanted = known_instance(terms, result, item, n, remaining)};
        goto done;
    }
    bool open_result = f.waits;
    for (uint32_t i = n; number && i-- > 0;) {
        if (f.value[i]) continue;
        if (!(number = left != 0)) continue;
        const TcSortEntry *part = &parts[--left];
        f.value[i] = part->name;
        if (!sorts[i]) continue;
        f.waits = false;
        if (part->sort && settle(&f, i, sorts[i], part->sort)) {
            if (f.waits) { again[i] = left + 1; compared = true; }
            continue;
        }
        *misfit = (TcMisfit){.parts = TC_NO_NUMBER, .part = left + 1, .sort = part->sort,
                             .wanted = known_instance(terms, sorts[i], item, i, remaining)};
        goto done;
    }
    if (!number || left) {
        memset(f.value, 0, n * sizeof(*f.value));
        misfit->parts = 0;
        if (expected) settle(&f, n, result, 0);
        for (uint32_t i = n; i-- > 0;) {
            if (f.value[i]) continue;
            ++misfit->parts;
            f.value[i] = item[0];
            if (sorts[i]) settle(&f, i, sorts[i], 0);
        }
        goto done;
    }
    TcTerm term = tc_expression(terms, item, n + 1);
    if (!term) goto done;
    for (uint32_t i = 0; compared && i < n; ++i) {
        if (!again[i]) continue;
        TcTerm wanted, sort = parts[again[i] - 1].sort;
        status = instance(terms, sorts[i], term, i, &wanted, remaining);
        if (status == TC_DECIDED_ADMITTED && tc_same_sort(terms, wanted, sort)) continue;
        if (status == TC_DECIDED_ADMITTED) status = TC_DECIDED_DECLINED;
        *misfit = (TcMisfit){.parts = TC_NO_NUMBER, .part = again[i], .sort = sort, .wanted = wanted};
        goto done;
    }
    TcTerm sort = expected;
    status = expected && !open_result ? TC_DECIDED_ADMITTED : instance(terms, result, term, n, &sort, remaining);
    if (status == TC_DECIDED_ADMITTED && open_result && !tc_same_sort(terms, sort, expected)) {
        *misfit = (TcMisfit){.parts = TC_NO_NUMBER, .sort = expected, .wanted = sort};
        status = TC_DECIDED_DECLINED;
    }
    if (status == TC_DECIDED_ADMITTED) *made = (TcSortEntry){term, sort};
done:
    if (f.open != f.few) free(f.open);
    if (sorts != few) free(sorts);
    return terms->failed ? TC_DECIDED_NO_MEMORY : status;
}

TcTerm tc_abstraction_sort(TcTerms *terms, TcTerm variable, TcTerm body) {
    TcTerm range = body;
    bool constant = true;
    if (!tc_indices_within(terms, body, 0)) {
        /* Without the variable, it is what it was outside the binder. */
        TcBinder *binder = tc_binder_new(terms);
        range = binder ? tc_binder_substitute(binder, body, tc_symbol(terms, "_", 1)) : 0;
        constant = range && tc_binder_shift(binder, range, 1) == body;
        tc_binder_free(binder);
        if (!constant) range = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
    }
    TcTerm item[] = {tc_symbol(terms, constant ? "Arrow" : "Pi", constant ? 5 : 2), variable, range};
    return item[0] && range ? tc_expression(terms, item, 3) : 0;
}

/* ---- The sorts of a program ------------------------------------------------ */

enum { USED = 1, UNIVERSE };

typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    TcTermMemo *notes;         /* NULL for a question */
    const TcTermMemo *used;
    TcTermMemo seen;
    TcInferredScope names;     /* the fields and variables that are open */
    TcBinder *binder;
    TcTerm *open;              /* sorts to look at */
    size_t count, capacity;
    TcTerm wrong;
    uint64_t *remaining;       /* for a note only what is computed counts */
} Sorts;

/* So many sorts make this one. The parts of any other sort are terms. */
static uint32_t former_parts(const TcTerms *terms, TcTerm sort) {
    uint32_t parts = tc_form_head(terms, sort, "Arrow") || tc_form_head(terms, sort, "Pi") ? 2 : sort_former(terms, sort);
    return tc_length(terms, sort) == parts + 1 ? parts : 0;
}

/* The body of an abstraction, with a new name of this sort for its variable. */
static TcTerm opened(Sorts *s, TcTerm abstraction, TcTerm sort) {
    TcTerms *terms = s->terms;
    TcTerm number = tc_integer(terms, (int64_t)s->names.count);
    TcTerm name = number ? tc_binding_form(terms, TC_BINDER_NAME, &number, 1) : 0;
    if (!s->binder) s->binder = tc_binder_new(terms);
    return s->binder && name && tc_record_name(terms, &s->names, name, sort) == TC_DECIDED_ADMITTED ?
        tc_binder_substitute(s->binder, tc_item(terms, abstraction, 1), name) : 0;
}

/* An application has the range that its function has at the arguments. Zero
 * if nothing says it. */
static TcTerm sort_of(Sorts *s, TcTerm term) {
    TcTerms *terms = s->terms;
    const size_t bottom = s->count;
    while (tc_binder_tag(terms, term) == TC_BINDER_APPLY && tc_length(terms, term) > 1) {
        if (!tc_push_u32(tc_memory_bytes, &s->open, &s->count, &s->capacity, term)) { terms->failed = true; return 0; }
        term = tc_item(terms, term, 1);
    }
    TcTerm sort = tc_formation_sort(terms, s->program, term, s->names.entry, s->names.count, s->remaining), domain;
    while (s->count > bottom) {
        TcTerm application = s->open[--s->count];
        for (uint32_t i = 2; sort && i < tc_length(terms, application); ++i)
            if (tc_function_scope(terms, &s->binder, sort, tc_item(terms, application, i), &domain, &sort, s->remaining) !=
                TC_DECIDED_ADMITTED) sort = 0;
    }
    return sort;
}

/* A sort that no built-in former makes. */
static TcDecision look_at_sort(Sorts *s, TcTerm sort) {
    TcTerms *terms = s->terms;
    if (!s->notes && tc_memo_get(s->used, sort)) return TC_DECIDED_ADMITTED;
    TcTerm term = tc_sort_view(terms, sort, tc_unknown(terms, 0), TC_NULLARY_APPLIED);
    TcTerm at = term ? sort_of(s, term) : 0;
    bool interrupted = !at && !*s->remaining;
    if (at) at = tc_sort_form(terms, at);
    if (terms->failed) return TC_DECIDED_NO_MEMORY;
    if (interrupted) return TC_DECIDED_INTERRUPTED;
    if (s->notes) {
        bool ok = tc_has_binding(terms, sort) || tc_memo_get(s->notes, sort) || tc_memo_put(s->notes, sort, USED);
        ok = ok && (!at || tc_has_binding(terms, at) || tc_memo_put(s->notes, at, UNIVERSE));
        return ok ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
    }
    return at && tc_memo_get(s->used, at) == UNIVERSE ?
        tc_infer_formation(terms, s->program, term, at, &s->names, s->remaining) : TC_DECIDED_DECLINED;
}

static TcDecision look_at_sorts(Sorts *s, TcTerm sort) {
    TcTerms *terms = s->terms;
    sort = sort ? tc_sort_form(terms, sort) : 0;
    if (!sort || !tc_push_u32(tc_memory_bytes, &s->open, &s->count, &s->capacity, sort)) return TC_DECIDED_NO_MEMORY;
    TcDecision status = TC_DECIDED_ADMITTED;
    while (status == TC_DECIDED_ADMITTED && s->count) {
        TcTerm at = s->open[--s->count];
        if (tc_memo_get(&s->seen, at)) continue;
        if (!tc_memo_put(&s->seen, at, USED)) return TC_DECIDED_NO_MEMORY;
        s->wrong = at;
        if (!s->notes) {
            if (!*s->remaining) return TC_DECIDED_INTERRUPTED;
            --*s->remaining;
        }
        uint32_t parts = former_parts(terms, at);
        if (!parts) status = look_at_sort(s, at);
        else if (parts == 2 && !s->notes && !tc_sort_universe(terms, s->program)) status = TC_DECIDED_DECLINED;
        for (uint32_t i = parts; status == TC_DECIDED_ADMITTED && i; --i) {
            TcTerm part = tc_item(terms, at, i);
            if (tc_binder_tag(terms, part) == TC_BINDER_LAMBDA) part = opened(s, part, tc_item(terms, at, 1));
            if (!part || !tc_push_u32(tc_memory_bytes, &s->open, &s->count, &s->capacity, part)) status = TC_DECIDED_NO_MEMORY;
        }
    }
    return status;
}

static TcDecision look_at_declaration(Sorts *s, TcTerm type, TcTypeForm form) {
    TcDecision status = TC_DECIDED_ADMITTED;
    TcTerm sort, abstraction;
    while (form != TC_TYPE_SORT && status == TC_DECIDED_ADMITTED && tc_telescope_field(s->terms, type, &sort, &abstraction)) {
        status = look_at_sorts(s, sort);
        if (status == TC_DECIDED_ADMITTED && !(type = opened(s, abstraction, sort))) status = TC_DECIDED_NO_MEMORY;
    }
    if (status == TC_DECIDED_ADMITTED && form != TC_TYPE_JUDGMENT)
        status = look_at_sorts(s, form == TC_TYPE_SORT ? type : tc_telescope_result(s->terms, type));
    tc_binder_free(s->binder);
    free(s->names.entry);
    free(s->seen.slots);
    free(s->open);
    return s->terms->failed ? TC_DECIDED_NO_MEMORY : status;
}

TcDecision tc_note_sorts(TcTerms *terms, const ProgramView *program, TcTermMemo *used, TcTerm type, TcTypeForm form,
                         uint64_t *remaining) {
    Sorts s = {.terms = terms, .program = program, .notes = used, .remaining = remaining};
    return look_at_declaration(&s, type, form);
}

TcDecision tc_sorts_formed(TcTerms *terms, const ProgramView *program, const TcTermMemo *used,
                           const TcConstructor *constructor, TcTerm *wrong, uint64_t *remaining) {
    Sorts s = {.terms = terms, .program = program, .used = used, .remaining = remaining};
    TcDecision status = look_at_declaration(&s, constructor->type, constructor->dependent ? TC_TYPE_CONSTRUCTOR : TC_TYPE_SORT);
    *wrong = s.wrong;
    return status;
}
