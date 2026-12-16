#include "tcalc_collection.h"

#include "tcalc_binder.h"
#include "tcalc_formation.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

static bool symbol_is(const TcTerms *terms, TcTerm term, const char *name) {
    if (!term || tc_kind(terms, term) != TC_SYMBOL) return false;
    size_t length;
    const char *text = tc_bytes(terms, term, &length);
    return length == strlen(name) && !memcmp(text, name, length);
}

static uint32_t width(const TcTerms *terms, TcTerm term) {
    return term && tc_kind(terms, term) == TC_EXPRESSION ? tc_length(terms, term) : 0;
}

TcCollectionKind tc_builtin_collection_kind(const TcTerms *terms, TcTerm head) {
    if (symbol_is(terms, head, "vec")) return TC_VECTOR;
    if (symbol_is(terms, head, "bag")) return TC_BAG;
    if (symbol_is(terms, head, "set")) return TC_SET;
    if (width(terms, head) == 2) {
        TcTerm constructor = tc_item(terms, head, 0);
        if (symbol_is(terms, constructor, "Vec")) return TC_VECTOR;
        if (symbol_is(terms, constructor, "HashBag")) return TC_BAG;
        if (symbol_is(terms, constructor, "HashSet")) return TC_SET;
    }
    return TC_NOT_COLLECTION;
}

const TcCollectionLaw *tc_collection_law(const TcCollectionLaw *laws, size_t count, TcTerm head) {
    for (size_t i = 0; i < count; ++i)
        if (laws[i].head == head) return &laws[i];
    return NULL;
}

static uint32_t carrier_width(const TcTerms *terms, TcTerm value, TcTerm head) {
    uint32_t arity = width(terms, value);
    return arity && tc_item(terms, value, 0) == head ? arity : 0;
}

static TcTerm pack(TcTerms *terms, const TcTerm *items, uint32_t width, const TcCollectionLaw *law) {
    if (law && width == 1 && law->unit) return law->unit;
    if (law && law->flatten && width == 2) return items[1];
    return tc_expression(terms, items, width);
}

static TcTerm normalize_application(TcTerms *terms, const TcTerm *items, uint32_t width,
                                     const TcCancellation *law) {
    if (law && width == 2 && items[0] == law->outer && carrier_width(terms, items[1], law->inner) == 2)
        return tc_item(terms, items[1], 1);
    return tc_expression(terms, items, width);
}

static bool rest_term(const TcTerms *terms, TcTerm term) {
    return width(terms, term) == 2 && symbol_is(terms, tc_item(terms, term, 0), "@rest");
}

/* In a normalized carrier, an empty selection makes the unit and a plural
 * selection keeps the carrier's head. A nested carrier may itself
 * erase a singleton or share this unit, so its written head need
 * not survive the match. */
static bool selects_one(const TcTerms *terms, const ProgramView *program,
                        TcTerm pattern, const TcCollectionLaw *law) {
    for (;;) {
        if (pattern == law->unit) return false;
        TcKind kind = tc_kind(terms, pattern);
        if (kind == TC_SYMBOL || kind == TC_STRING || kind == TC_INTEGER || kind == TC_BIG_INTEGER)
            return true;
        if (!width(terms, pattern)) return false;
        TcTerm head = tc_item(terms, pattern, 0);
        TcKind head_kind = tc_kind(terms, head);
        if (head == law->head || (head_kind != TC_SYMBOL && head_kind != TC_STRING)) return false;
        if (!program || head == program->cancellation.outer) return false;
        const TcCollectionLaw *inner = tc_collection_law(program->collection, program->collections, head);
        if (!inner || (!inner->flatten && !inner->unit)) return true;
        /* A group of the outer carrier is a singleton at a different
         * flattening head. A fixed first field must match that whole
         * group or disappear at the inner unit. */
        if (tc_length(terms, pattern) == 1) return false;
        pattern = tc_item(terms, pattern, 1);
        if (pattern == inner->unit || rest_term(terms, pattern)) return false;
        /* Beyond a distinct unit another carrier could erase to that
         * unit. Keep that reading available. */
        if (inner->unit && inner->unit != law->unit && width(terms, pattern) &&
            tc_collection_law(program->collection, program->collections, tc_item(terms, pattern, 0)))
            return false;
    }
}

static void *grow(void *items, size_t *capacity, size_t count, size_t unit) {
    if (count <= *capacity) return items;
    size_t limit = SIZE_MAX / unit;
    if (count > limit) return NULL;
    size_t size = *capacity <= limit / 2 ? 2 * *capacity : limit;
    if (size < count) size = count;
    void *result = realloc(items, size * unit);
    if (result) *capacity = size;
    return result;
}

/* Positional unification of two open patterns may propose an instance.
 * A carrier permits other assignments, including when its constructor
 * is supplied by the built-in collection grammar. */
TcDecision tc_positional_patterns(const TcTerms *terms, const ProgramView *program, TcTerm first,
                                   TcTerm second, uint64_t *remaining) {
    size_t count = 2, capacity = 0;
    TcTerm *todo = grow(NULL, &capacity, count, sizeof(*todo));
    if (!todo) return TC_DECIDED_NO_MEMORY;
    todo[0] = first;
    todo[1] = second;
    TcDecision status = TC_DECIDED_ADMITTED;
    while (count) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm value = todo[--count];
        uint32_t n = width(terms, value);
        if (!n) continue;
        TcTerm head = tc_item(terms, value, 0);
        if (head == program->cancellation.outer || tc_builtin_collection_kind(terms, head) ||
            tc_collection_law(program->collection, program->collections, head)) {
            status = TC_DECIDED_DECLINED;
            break;
        }
        if (n > SIZE_MAX - count) { status = TC_DECIDED_NO_MEMORY; break; }
        TcTerm *more = grow(todo, &capacity, count + n, sizeof(*more));
        if (!more) { status = TC_DECIDED_NO_MEMORY; break; }
        todo = more;
        for (uint32_t j = 0; j < n; ++j) todo[count++] = tc_item(terms, value, j);
    }
    free(todo);
    return status;
}

/* Advance the last choice with an alternative. The shorter prefix names
 * the whole remaining search, including choices in nested carriers. */
static bool advance(TcCollectionSearch *search) {
    while (search->length) {
        TcCollectionChoice *choice = &search->choice[search->length - 1];
        if (++choice->index < choice->count) return true;
        --search->length;
    }
    return false;
}

static bool choose(TcCollectionSearch *search, size_t at, size_t count, size_t *index) {
    if (count == 1) { *index = 0; return true; }
    if (at == search->length) {
        TcCollectionChoice *choices = grow(search->choice, &search->capacity, at + 1, sizeof(*choices));
        if (!choices) return false;
        search->choice = choices;
        search->choice[search->length++] = (TcCollectionChoice){0, count};
    }
    *index = search->choice[at].index;
    return true;
}

/* Only a genuine branch contributes an address component. A pinned
 * component is checked against the alternatives at this very position,
 * after all choices to its left have taken effect. */
static TcDecision member_choice(const TcTerms *terms, TcCollectionSearch *search,
                                size_t *used, size_t count, size_t *index) {
    if (count == 1) { *index = 0; return TC_DECIDED_ADMITTED; }
    size_t i = (*used)++;
    if (!search->selection)
        return choose(search, i, count, index) ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
    if (i + 1 >= width(terms, search->selection)) return TC_DECIDED_DECLINED;
    TcTerm field = tc_item(terms, search->selection, (uint32_t)(i + 1));
    if (tc_kind(terms, field) != TC_INTEGER) return TC_DECIDED_DECLINED;
    int64_t k = tc_value(terms, field);
    if (k < 0 || (uint64_t)k >= count) return TC_DECIDED_DECLINED;
    *index = (size_t)k;
    return TC_DECIDED_ADMITTED;
}

TcTerm tc_collection_choices(TcTerms *terms, const TcCollectionSearch *search) {
    if (search->selection) return search->selection;
    if (!search->length || search->length >= UINT32_MAX) return 0;
    TcTerm *fields = calloc(search->length + 1, sizeof(*fields));
    if (!fields) return 0;
    fields[0] = tc_symbol(terms, "choose", 6);
    for (size_t i = 0; i < search->length; ++i)
        fields[i + 1] = tc_integer(terms, (int64_t)search->choice[i].index);
    TcTerm choices = tc_expression(terms, fields, (uint32_t)(search->length + 1));
    free(fields);
    return choices;
}

/* A member of a flattening carrier may itself stand for a subcollection.
 * Vectors split at a boundary, bags partition their occurrences, and sets
 * cover their classes. Leftover members keep their original order. */
static TcDecision group(TcTerms *terms, TcCollectionSearch *search, size_t *choices,
                        TcCollectionKind kind, const TcCollectionLaw *law, TcTerm *members, uint32_t actual,
                        uint32_t *left, TcTerm *selected, uint32_t *size, TcTerm *value,
                        const TcSpelling *labels, TcSpelling *picked,
                        uint64_t *remaining) {
    uint32_t prefix = 0;
    if (kind == TC_VECTOR) {
        size_t length;
        size_t alternatives = (size_t)*left + 1;
        if (alternatives == 0) return TC_DECIDED_NO_MEMORY;
        TcDecision status = member_choice(terms, search, choices, alternatives, &length);
        if (status != TC_DECIDED_ADMITTED) return status;
        prefix = (uint32_t)length;
    }
    uint32_t n = 1;
    for (uint32_t j = 1; j < actual; ++j) {
        if (!members[j]) continue;
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        size_t action;
        if (kind == TC_VECTOR) action = n <= prefix;
        else {
            TcDecision status = member_choice(terms, search, choices, kind == TC_SET ? 3 : 2, &action);
            if (status != TC_DECIDED_ADMITTED) return status;
        }
        if (!action) continue;
        if (labels) picked[n] = labels[j];
        selected[n++] = members[j];
        if (action == 1) { members[j] = 0; --*left; }
    }
    *value = pack(terms, selected, n, law);
    *size = n - 1;
    return *value ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* Arrange the selected terms beside the wrapped residual. This is a
 * transient matching value. It is never put into the surrounding store. */
static TcDecision align_carrier(TcTerms *terms, TcCollectionSearch *search, size_t *choices,
                                const ProgramView *program, TcTerm pattern, TcTerm subject, TcTerm head,
                                TcCollectionKind kind,
                                const TcCollectionLaw *law, TcTerm subject_sort,
                                TcTerm *view, TcSpelling *style, uint64_t *remaining) {
    uint32_t arity = tc_length(terms, pattern), packed = carrier_width(terms, subject, head);
    bool empty = law && subject == law->unit;
    if (!packed && !empty) {
        if (!law || !law->flatten || (law->sort && subject_sort && law->sort != subject_sort))
            return TC_DECIDED_DECLINED;
        search->needs_formation |= law->sort && !subject_sort;
    }
    uint32_t actual = packed ? packed : empty ? 1 : 2;
    bool has_rest = arity > 1 && rest_term(terms, tc_item(terms, pattern, arity - 1));
    uint32_t end = arity - (uint32_t)has_rest;
    TcTerm *members = calloc(actual, sizeof(*members));
    TcTerm *aligned = calloc(arity, sizeof(*aligned));
    bool flatten = law && law->flatten;
    TcTerm *selected_group = flatten ? calloc(actual, sizeof(*selected_group)) : NULL;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    /* A matching view can insert a carrier around a singleton, split
     * equal occurrences, or put selected fields inside a new remainder.
     * Carry the labels at the choice itself. Equality of the resulting
     * terms cannot recover which occurrences supplied those fields. */
    TcSpelling *labels = *style ? calloc(actual, sizeof(*labels)) : NULL;
    TcSpelling *names = *style ? calloc(arity, sizeof(*names)) : NULL;
    TcSpelling *picked = *style && flatten ? calloc(actual, sizeof(*picked)) : NULL;
    if (!members || !aligned || (flatten && !selected_group) ||
        (*style && (!labels || !names || (flatten && !picked)))) goto done;
    if (selected_group) selected_group[0] = head;
    for (uint32_t i = 1; i < actual; ++i) {
        members[i] = packed ? tc_item(terms, subject, i) : subject;
        if (labels) labels[i] = packed ? tc_spell_child(terms, *style, i) : *style;
    }
    aligned[0] = head;
    uint32_t left = actual - 1;
    for (uint32_t i = 1; i < end; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm field = tc_item(terms, pattern, i);
        bool flexible = flatten && !selects_one(terms, program, field, law);
        bool nested = flexible && width(terms, field) && tc_item(terms, field, 0) != head &&
            tc_collection_law(program->collection, program->collections, tc_item(terms, field, 0));
        /* If all remaining fields must consume a member each, their
         * width determines this field's share in a vector or bag. */
        if (nested && !has_rest && left == end - i && kind != TC_SET) {
            uint32_t j = i + 1;
            while (j < end && selects_one(terms, program, tc_item(terms, pattern, j), law)) ++j;
            if (j == end) flexible = false;
        }
        size_t selected = 0;
        bool split = false;
        if ((!flexible || nested) && kind != TC_VECTOR && left) {
            size_t alternatives = left;
            if (kind == TC_SET) {
                if (alternatives > SIZE_MAX / 2) goto done;
                alternatives *= 2;
            }
            /* Retain each single-member address. The extra branch
             * selects an empty or plural group, never another copy
             * of a single-member proof. */
            split = flexible && alternatives > 1;
            status = member_choice(terms, search, choices, alternatives + split, &selected);
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (split && selected != alternatives) flexible = false;
        }
        if (flexible) {
            uint32_t size;
            status = group(terms, search, choices, kind, law, members, actual, &left,
                           selected_group, &size, &aligned[i], labels, picked, remaining);
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (split && size == 1) { status = TC_DECIDED_DECLINED; goto done; }
            if (names && size)
                names[i] = size == 1 ? picked[1] : tc_spell(terms, 0, NULL, 0, picked, size + 1);
            continue;
        }
        if (!left) { status = TC_DECIDED_DECLINED; goto done; }
        bool retain = kind == TC_SET && selected % 2 != 0;
        if (kind == TC_SET) selected /= 2;
        for (uint32_t j = 1; j < actual; ++j) {
            if (!members[j]) continue;
            if (selected) { --selected; continue; }
            aligned[i] = members[j];
            if (names) names[i] = labels[j];
            if (!retain) { members[j] = 0; --left; }
            break;
        }
    }
    status = TC_DECIDED_NO_MEMORY;
    if (!has_rest && left) { status = TC_DECIDED_DECLINED; goto done; }
    if (has_rest) {
        uint32_t n = 1;
        members[0] = law ? law->rest : head;
        for (uint32_t i = 1; i < actual; ++i) if (members[i]) {
            if (labels) labels[n] = labels[i];
            members[n++] = members[i];
        }
        TcTerm residual = tc_expression(terms, members, n);
        TcTerm marker = tc_item(terms, tc_item(terms, pattern, end), 0);
        TcTerm args[2] = {marker, residual};
        aligned[end] = residual ? tc_expression(terms, args, 2) : 0;
        if (!aligned[end]) goto done;
        if (names) {
            TcSpelling rest[] = {0, tc_spell(terms, 0, NULL, 0, labels, n)};
            names[end] = tc_spell(terms, 0, NULL, 0, rest, 2);
        }
    }
    *view = tc_expression(terms, aligned, arity);
    if (names) *style = tc_spell(terms, 0, NULL, 0, names, arity);
    if (*view && !terms->failed) status = TC_DECIDED_ADMITTED;
done:
    free(labels);
    free(names);
    free(picked);
    free(selected_group);
    free(aligned);
    free(members);
    return status;
}

static TcDecision assemble(TcTerms *terms, const TcTerm *children, uint32_t arity,
                           TcCollectionKind kind, bool splice, const TcCollectionLaw *law,
                           TcTerm *value, uint64_t *remaining) {
    size_t capacity = arity;
    TcTerm *items = calloc(capacity, sizeof(*items));
    if (!items) return TC_DECIDED_NO_MEMORY;
    TcTerm head = children[0];
    items[0] = head;
    uint32_t n = 1;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 1; i < arity; ++i) {
        TcTerm child = children[i];
        bool rest = rest_term(terms, child);
        if (rest && !splice) { status = TC_DECIDED_DECLINED; goto done; }
        if (rest) child = tc_item(terms, child, 1);
        TcTerm payload = law ? law->rest : head;
        uint32_t arity_to_splice = rest ? carrier_width(terms, child, payload) :
            law && law->flatten ? carrier_width(terms, child, head) : 0;
        bool folded = law && payload == head;
        if (rest && !arity_to_splice && !(folded && (law->flatten || child == law->unit))) {
            status = TC_DECIDED_DECLINED;
            goto done;
        }
        if (law && child == law->unit) continue;
        uint32_t added = arity_to_splice ? arity_to_splice - 1 : 1;
        if (added > UINT32_MAX - n) goto done;
        if (added > *remaining) { *remaining = 0; status = TC_DECIDED_INTERRUPTED; goto done; }
        *remaining -= added;
        TcTerm *grown = grow(items, &capacity, (size_t)n + added, sizeof(*grown));
        if (!grown) goto done;
        items = grown;
        if (arity_to_splice) {
            for (uint32_t j = 1; j < arity_to_splice; ++j) items[n++] = tc_item(terms, child, j);
        } else items[n++] = child;
    }
    bool ok = kind == TC_VECTOR || tc_sort_terms(terms, items + 1, n - 1);
    if (ok && kind == TC_SET) {
        uint32_t kept = 1;
        for (uint32_t i = 1; i < n; ++i)
            if (kept == 1 || items[kept - 1] != items[i]) items[kept++] = items[i];
        n = kept;
    }
    *value = ok ? pack(terms, items, n, law) : 0;
    if (*value) status = TC_DECIDED_ADMITTED;
done:
    free(items);
    return status;
}

typedef struct {
    TcTerm pattern, subject;
    size_t offset;
    uint32_t next, arity;
    const TcCollectionLaw *law;
    TcCollectionKind kind;
    TcSpelling names;
} CollectionFrame;

/* Follow one particular occurrence through assembly. The semantic walk
 * already found the normal form of each child. Reuse those results so
 * display names can neither change the match nor spend proof work. */
typedef struct {
    const ProgramView *program;
    const TcTermMemo *forms;
} Assembly;

static TcTerm image_of(Assembly a, TcTerm term) {
    TcTerm found = tc_memo_get(a.forms, term);
    return found ? found : term;
}

static TcSpelling assembly_names(TcTerms *, Assembly, TcTerm, TcSpelling, TcTerm);

/* Select the i-th surviving copy. Flattening and splicing both preserve
 * the order of equal occurrences. A set keeps the first such copy. */
static bool member_names(TcTerms *terms, Assembly a, TcTerm source, TcSpelling style, TcTerm head,
                         bool flatten, TcTerm member, uint32_t *copy, TcSpelling *out) {
    for (uint32_t i = 1; i < width(terms, source); ++i) {
        TcTerm raw = tc_item(terms, source, i);
        TcSpelling child = tc_spell_child(terms, style, i);
        bool rest = rest_term(terms, raw);
        if (rest) {
            raw = tc_item(terms, raw, 1);
            child = tc_spell_child(terms, child, 1);
        }
        TcTerm item = image_of(a, raw);
        if (item == member) {
            if (!*copy) {
                *out = assembly_names(terms, a, raw, child, item);
                return true;
            }
            --*copy;
        } else if (rest || (flatten && carrier_width(terms, item, head))) {
            TcSpelling part = assembly_names(terms, a, raw, child, item);
            if (member_names(terms, a, item, part, head, flatten, member, copy, out)) return true;
        }
    }
    return false;
}

static TcSpelling assembly_names(TcTerms *terms, Assembly a, TcTerm from, TcSpelling style, TcTerm to) {
    if (!style || !tc_has_binding(terms, to)) return 0;
    if (from == to) return style;
    uint32_t m = width(terms, from), n = width(terms, to);
    if (!m || !n) return 0;
    TcTerm head = tc_item(terms, from, 0);
    const ProgramView *p = a.program;
    const TcCollectionLaw *law = tc_collection_law(p->collection, p->collections, head);
    bool collection = law || tc_builtin_collection_kind(terms, head) != TC_NOT_COLLECTION;
    bool flatten = law && law->flatten;
    if (head != tc_item(terms, to, 0)) {
        uint32_t copy = 0;
        TcSpelling member;
        if (collection && member_names(terms, a, from, style, head, flatten, to, &copy, &member)) return member;
        if (m == 2 && head == p->cancellation.outer) {
            TcTerm child = tc_item(terms, from, 1);
            TcSpelling inside = assembly_names(terms, a, child, tc_spell_child(terms, style, 1), image_of(a, child));
            return tc_spell_child(terms, inside, 1);
        }
        return 0;
    }
    TcSpelling *children = calloc(n, sizeof *children);
    if (!children) { terms->failed = true; return 0; }
    for (uint32_t i = 1; i < n; ++i) {
        TcTerm value = tc_item(terms, to, i);
        if (!tc_has_binding(terms, value)) continue;
        if (collection) {
            uint32_t copy = 0;
            for (uint32_t k = 1; k < i; ++k)
                if (tc_item(terms, to, k) == value) ++copy;
            if (member_names(terms, a, from, style, head, flatten, value, &copy, &children[i])) continue;
        }
        if (i < m)
            children[i] = assembly_names(terms, a, tc_item(terms, from, i), tc_spell_child(terms, style, i), value);
    }
    TcSpelling answer = tc_spell_like(terms, to, style, children, n);
    free(children);
    return answer;
}

/* Both views and values are built on the same term traversal. Matching
 * follows rigid fields of the pattern. Assembly rebuilds actual carrier
 * values after substitution and leaves all other term structure intact. */
static TcDecision walk(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                       TcTerm subject, bool splice, const ProgramView *program,
                       const TcSortEntry *opened, size_t openings, TcTerm *value,
                       TcSpelling *spelling, uint64_t *remaining) {
    TcTerm original = subject;
    TcSpelling style = search ? search->source_names : 0;
    TcSpelling *labels = NULL;
    size_t label_cap = 0;
    if (!subject) return TC_DECIDED_DECLINED;
    if (search) search->needs_formation = false;
    CollectionFrame *stack = NULL;
    TcTerm *items = NULL;
    size_t depth = 0, capacity = 0, children = 0, item_cap = 0, choices = 0;
    TcTerm result = 0;
    /* Value assembly is independent of the path. Carrier choices in a
     * pattern belong to individual occurrences, even on a shared term. */
    TcTermMemo assembled = {0};
    bool plain = !search && !program->collections &&
                 !program->cancellation.outer && !program->cancellation.inner;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    for (;;) {
        if (subject) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            if (!search) {
                result = plain && subject < program->carrier_free_count &&
                         program->carrier_free[subject] ? subject : tc_memo_get(&assembled, subject);
                if (result) {
                    subject = 0;
                    continue;
                }
            }
            uint32_t arity = width(terms, subject);
            TcTerm head = arity ? tc_item(terms, subject, 0) : 0;
            const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
            TcCollectionKind kind = search ? TC_NOT_COLLECTION : law ? law->kind : tc_builtin_collection_kind(terms, head);
            bool descend = !search;
            if (search && width(terms, pattern)) {
                TcTerm written = tc_item(terms, pattern, 0);
                const TcCollectionLaw *pattern_law = tc_collection_law(program->collection, program->collections, written);
                TcCollectionKind selected = pattern_law ? pattern_law->kind : tc_builtin_collection_kind(terms, written);
                if (selected != TC_NOT_COLLECTION) {
                    /* The element index may be a pattern. Partition the
                     * actual carrier, keeping its entire head in the view
                     * and in any remainder. The regular matcher then
                     * checks the index with the other occurrences. */
                    TcTerm carrier = written;
                    if (!pattern_law && width(terms, written) == 2 && !tc_ground(terms, written) &&
                        width(terms, head) == 2 && selected == tc_builtin_collection_kind(terms, head))
                        carrier = head;
                    TcTerm sort = pattern_law && pattern_law->sort && head != written ?
                        tc_formation_sort(terms, program, subject, opened, openings) : 0;
                    status = align_carrier(terms, search, &choices, program, pattern, subject, carrier,
                                           selected, pattern_law, sort, &subject, &style, remaining);
                    if (status != TC_DECIDED_ADMITTED) break;
                    arity = tc_length(terms, subject);
                    head = carrier;
                }
                TcBinderTag binder = tc_binder_tag(terms, pattern);
                descend = arity == tc_length(terms, pattern) &&
                          binder != TC_BINDER_APPLY && binder != TC_BINDER_TEXT;
            }
            result = subject;
            if (descend && arity) {
                status = TC_DECIDED_NO_MEMORY;
                if (arity > SIZE_MAX - children) break;
                CollectionFrame *frames = grow(stack, &capacity, depth + 1, sizeof(*frames));
                if (!frames) break;
                stack = frames;
                TcTerm *arguments = grow(items, &item_cap, children + arity, sizeof(*arguments));
                if (!arguments) break;
                items = arguments;
                if (style) {
                    TcSpelling *expanded = grow(labels, &label_cap, children + arity, sizeof(*labels));
                    if (!expanded) break;
                    labels = expanded;
                }
                uint32_t first = kind == TC_NOT_COLLECTION ? 0 : 1;
                items[children] = head;
                if (first == arity) {
                    result = pack(terms, items + children, arity, law);
                    if (!result) break;
                } else {
                    stack[depth++] = (CollectionFrame){pattern, subject, children, first, arity, law, kind, style};
                    children += arity;
                    if (style) style = tc_spell_child(terms, style, first);
                    if (search) pattern = tc_item(terms, pattern, first);
                    subject = tc_item(terms, subject, first);
                    continue;
                }
            }
        }
        if (!depth) { *value = result; status = TC_DECIDED_ADMITTED; break; }
        CollectionFrame *frame = &stack[depth - 1];
        TcTerm *arguments = items + frame->offset;
        if (frame->names) labels[frame->offset + frame->next] = style;
        arguments[frame->next++] = result;
        if (frame->next < frame->arity) {
            if (frame->names) style = tc_spell_child(terms, frame->names, frame->next);
            subject = tc_item(terms, frame->subject, frame->next);
            if (search) pattern = tc_item(terms, frame->pattern, frame->next);
        } else {
            if (frame->kind == TC_NOT_COLLECTION) {
                result = normalize_application(terms, arguments, frame->arity, search ? NULL : &program->cancellation);
                if (!result) { status = TC_DECIDED_NO_MEMORY; break; }
            } else {
                status = assemble(terms, arguments, frame->arity, frame->kind, splice,
                                  frame->law, &result, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if (frame->names)
                style = tc_spell_like(terms, 0, frame->names, labels + frame->offset, frame->arity);
            if (!search && depth > 1) tc_memo_put(&assembled, frame->subject, result);
            children = frame->offset;
            --depth;
            subject = 0;
        }
    }
    if (search && choices < search->length) search->length = choices;
    if (search && search->selection && status == TC_DECIDED_ADMITTED &&
        (!choices || choices + 1 != width(terms, search->selection)))
        status = TC_DECIDED_DECLINED;
    if (search) search->view_names = style;
    if (terms->failed) status = TC_DECIDED_NO_MEMORY;
    if (status == TC_DECIDED_ADMITTED && spelling && *spelling)
        *spelling = assembly_names(terms, (Assembly){program,&assembled}, original, *spelling, *value);
    free(assembled.slots);
    free(labels);
    free(stack);
    free(items);
    return status;
}

TcDecision tc_collection_next(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                              TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                              TcTerm *view, uint64_t *remaining) {
    while (!search->advance || advance(search)) {
        TcDecision status = walk(terms, search, pattern, subject, false, program, opened, openings, view, NULL, remaining);
        search->advance = status != TC_DECIDED_INTERRUPTED;
        if (status != TC_DECIDED_DECLINED) return status;
    }
    return TC_DECIDED_DECLINED;
}

void tc_collection_search_free(TcCollectionSearch *search) { free(search->choice); }

/* A vector selects a segment. A bag or set gives each member a disposition
 * of 0 (stay), 1 (consume), or 2 (select and retain). */
static TcDecision split_cut(TcTerms *terms, TcTerm subject, const TcCollectionLaw *law, uint32_t arity,
                             uint32_t start, uint32_t length, const uint8_t *actions,
                             uint32_t spelling, TcCollectionCut *cut, uint64_t *remaining) {
    if (arity - 1 > *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
    *remaining -= arity - 1;
    if (arity == UINT32_MAX) return TC_DECIDED_NO_MEMORY;
    TcTerm *members = calloc(arity + 1, sizeof(*members));
    TcTerm *selected = calloc(arity, sizeof(*selected));
    TcSpelling *labels = spelling ? calloc(arity + 1, 2 * sizeof(*labels)) : NULL;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!members || !selected || (spelling && !labels)) goto done;
    members[0] = selected[0] = law->head;
    uint32_t kept = 1, size = 1;
    for (uint32_t j = 0; j < arity - 1; ++j) {
        unsigned action = actions ? actions[j] : (j >= start && j - start < length);
        TcTerm member = tc_item(terms, subject, j + 1);
        if (labels) {
            TcSpelling child = tc_spell_child(terms, spelling, j + 1);
            if (action) labels[(size_t)arity + 1 + size] = child;
            if (action != 1) labels[kept] = child;
        }
        if (action) selected[size++] = member;
        if (action != 1) members[kept++] = member;
    }
    /* Both counts include the head. An empty frame is the root.
     * A singleton part of a flattened carrier is the member itself,
     * addressed by its port whether consumed or retained. */
    if (kept == 1 || size == 2) { status = TC_DECIDED_DECLINED; goto done; }
    TcTerm part = pack(terms, selected, size, law);
    if (!part || start >= kept) goto done;
    /* A cut is one ordinary hole. Group the selected occurrences at
     * that position, retaining every untouched occurrence in order. */
    uint32_t item = start + 1;
    memmove(members + item + 1, members + item, (kept - item) * sizeof(*members));
    members[item] = part;
    TcTerm frame = tc_expression(terms, members, kept + 1);
    if (!frame) goto done;
    *cut = (TcCollectionCut){.part = part, .frame = frame, .item = item};
    if (labels) {
        TcSpelling *picked = labels + arity + 1;
        cut->part_names = law->flatten && size == 2 ? picked[1] :
                          tc_spell(terms, part, NULL, 0, picked, size);
        memmove(labels + item + 1, labels + item, (kept - item) * sizeof(*labels));
        labels[item] = cut->part_names;
        cut->frame_names = tc_spell(terms, frame, NULL, 0, labels, kept + 1);
    }
    status = terms->failed ? TC_DECIDED_NO_MEMORY : TC_DECIDED_ADMITTED;
done:
    free(labels);
    free(selected);
    free(members);
    return status;
}

static TcTerm cut_selection(TcTerms *terms, uint32_t members, uint32_t start, uint32_t length,
                             const uint8_t *actions) {
    if (!actions) {
        TcTerm fields[] = {tc_symbol(terms, "segment", 7), tc_integer(terms, start), tc_integer(terms, length)};
        return tc_expression(terms, fields, 3);
    }
    TcTerm *fields = calloc((size_t)members + 1, sizeof(*fields));
    if (!fields) return 0;
    uint32_t count = 1;
    fields[0] = tc_symbol(terms, "cut", 3);
    for (uint32_t i = 0; i < members; ++i) {
        if (!actions[i]) continue;
        TcTerm position = tc_integer(terms, i);
        if (actions[i] == 2) {
            TcTerm port[] = {tc_symbol(terms, "keep", 4), position};
            position = tc_expression(terms, port, 2);
        }
        fields[count++] = position;
    }
    TcTerm result = tc_expression(terms, fields, count);
    free(fields);
    return result;
}

TcDecision tc_collection_cut_next(TcTerms *terms, TcCollectionSearch *search, TcTerm subject,
                                  const TcCollectionLaw *law, bool witness, uint32_t spelling, TcCollectionCut *cut,
                                  uint64_t *remaining) {
    uint32_t arity = carrier_width(terms, subject, law->head);
    if (arity <= 1) return TC_DECIDED_DECLINED;
    uint32_t members = arity - 1;
    bool vector = law->kind == TC_VECTOR;
    uint8_t *actions = vector ? NULL : malloc(members);
    if (!vector && !actions) return TC_DECIDED_NO_MEMORY;
    TcDecision status = TC_DECIDED_DECLINED;
    while (!search->advance || advance(search)) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        size_t choices = 0, start = 0, length = 0;
        if (vector) {
            if (!choose(search, choices++, arity, &start)) { status = TC_DECIDED_NO_MEMORY; break; }
            size_t widths = (size_t)arity - start;
            if (!choose(search, choices, widths, &length)) { status = TC_DECIDED_NO_MEMORY; break; }
            if (widths > 1) ++choices;
        } else {
            size_t options = law->kind == TC_SET ? 3 : 2;
            for (uint32_t i = 0; i < members; ++i) {
                size_t action;
                if (!choose(search, choices++, options, &action)) { free(actions); return TC_DECIDED_NO_MEMORY; }
                actions[i] = (uint8_t)action;
            }
        }
        if (choices < search->length) search->length = choices;
        status = split_cut(terms, subject, law, arity, (uint32_t)start, (uint32_t)length, actions, spelling, cut, remaining);
        search->advance = status != TC_DECIDED_INTERRUPTED;
        if (status == TC_DECIDED_DECLINED) continue;
        if (status == TC_DECIDED_ADMITTED && witness) {
            cut->selection = cut_selection(terms, members, (uint32_t)start, (uint32_t)length, actions);
            if (!cut->selection) status = TC_DECIDED_NO_MEMORY;
        }
        break;
    }
    free(actions);
    return status;
}

static bool cut_position(const TcTerms *terms, TcTerm term, uint32_t limit, uint32_t *value) {
    if (tc_kind(terms, term) != TC_INTEGER) return false;
    int64_t index = tc_value(terms, term);
    if (index < 0 || (uint64_t)index > limit) return false;
    *value = (uint32_t)index;
    return true;
}

TcDecision tc_collection_cut_at(TcTerms *terms, TcTerm subject, const TcCollectionLaw *law,
                                TcTerm selection, uint32_t spelling, TcCollectionCut *cut, uint64_t *remaining) {
    uint32_t arity = carrier_width(terms, subject, law->head), fields = width(terms, selection);
    if (arity <= 1 || !fields) return TC_DECIDED_DECLINED;
    uint32_t members = arity - 1, start = 0, length = 0;
    TcTerm kind = tc_item(terms, selection, 0);
    uint8_t *actions = NULL;
    if (law->kind == TC_VECTOR) {
        if (fields != 3 || !symbol_is(terms, kind, "segment") ||
            !cut_position(terms, tc_item(terms, selection, 1), members, &start) ||
            !cut_position(terms, tc_item(terms, selection, 2), members - start, &length)) return TC_DECIDED_DECLINED;
    } else {
        if (!symbol_is(terms, kind, "cut") || fields > arity) return TC_DECIDED_DECLINED;
        actions = calloc(members, sizeof(*actions));
        if (!actions) return TC_DECIDED_NO_MEMORY;
        uint32_t next = 0;
        for (uint32_t i = 1; i < fields; ++i) {
            TcTerm port = tc_item(terms, selection, i);
            bool keep = width(terms, port) == 2 && symbol_is(terms, tc_item(terms, port, 0), "keep");
            if (keep) port = tc_item(terms, port, 1);
            uint32_t index;
            if (!cut_position(terms, port, members - 1, &index) || index < next || (keep && law->kind != TC_SET)) {
                free(actions);
                return TC_DECIDED_DECLINED;
            }
            actions[index] = keep ? 2 : 1;
            next = index + 1;
        }
    }
    TcDecision status = split_cut(terms, subject, law, arity, start, length, actions, spelling, cut, remaining);
    free(actions);
    if (status == TC_DECIDED_ADMITTED) cut->selection = selection;
    return status;
}

/* In the absence of declared value laws the only non-identity cases
 * are built-in carriers. On a closed subtree without one, reassembly
 * interns the same children under the same head, in either splice mode.
 * A recycled or later id has no fact until its children are known. */
uint8_t *tc_carrier_free_terms(const TcTerms *terms) {
    uint8_t *plain = calloc(terms->nodes, sizeof(*plain));
    if (!plain) return NULL;
    for (size_t i = 1; i < terms->nodes; ++i) {
        const TcNode *node = &terms->node[i];
        if (node->kind == TC_RECYCLED_NODE || !node->ground || node->binding) continue;
        if (node->kind == TC_EXPRESSION && node->length) {
            const TcTerm *children = terms->item + node->start;
            if (tc_binder_tag(terms, (TcTerm)i) != TC_SYNTAX || tc_free_name(terms, (TcTerm)i) ||
                symbol_is(terms, children[0], "@bind") ||
                tc_builtin_collection_kind(terms, children[0]) != TC_NOT_COLLECTION) continue;
            uint32_t j = 0;
            while (j < node->length && plain[children[j]]) ++j;
            if (j != node->length) continue;
        }
        plain[i] = 1;
    }
    return plain;
}

TcDecision tc_normalize_value(TcTerms *terms, TcTerm input, bool splice,
                              const ProgramView *program, TcTerm *value, uint64_t *remaining) {
    return tc_normalize_presented(terms, input, splice, program, value, NULL, remaining);
}

TcDecision tc_normalize_presented(TcTerms *terms, TcTerm input, bool splice,
                                  const ProgramView *program, TcTerm *value, TcSpelling *spelling, uint64_t *remaining) {
    return walk(terms, NULL, 0, input, splice, program, NULL, 0, value, spelling, remaining);
}
