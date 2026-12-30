#include "tcalc_collection.h"

#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_derivation.h"
#include "tcalc_digits.h"
#include "tcalc_formation.h"
#include "tcalc_lists.generated.h"
#include "tcalc_term_facts.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

TcCollectionKind tc_builtin_collection_kind(const TcTerms *terms, TcTerm head) {
    if (tc_symbol_is(terms, head, "vec")) return TC_VECTOR;
    if (tc_symbol_is(terms, head, "bag")) return TC_BAG;
    if (tc_symbol_is(terms, head, "set")) return TC_SET;
    if (tc_arity(terms, head) == 2) {
        TcTerm constructor = tc_item(terms, head, 0);
        if (tc_symbol_is(terms, constructor, "Vec")) return TC_VECTOR;
        if (tc_symbol_is(terms, constructor, "HashBag")) return TC_BAG;
        if (tc_symbol_is(terms, constructor, "HashSet")) return TC_SET;
    }
    return TC_NOT_COLLECTION;
}

const TcCollectionLaw *tc_collection_law(const TcCollectionLaw *laws, size_t count, TcTerm head) {
    for (size_t i = 0; i < count; ++i)
        if (laws[i].head == head) return &laws[i];
    return NULL;
}

/* Whether a number has no value but itself: its digits are no carriers, and the program has no law about them. */
static bool plain_digits(const TcTerms *terms, const ProgramView *program) {
    TcTerm digit[3];
    if (!tc_digits_constructors(terms, digit)) return false;
    for (int i = 1; i < 3; ++i)
        if (tc_builtin_collection_kind(terms, digit[i]) != TC_NOT_COLLECTION) return false;
    if (!program) return true;
    for (size_t i = 0; i < program->collections; ++i)
        if (tc_digits_name(terms, program->collection[i].head)) return false;
    return !tc_digits_name(terms, program->cancellation.outer);
}

static uint32_t carrier_width(const TcTerms *terms, TcTerm value, TcTerm head) {
    uint32_t arity = tc_arity(terms, value);
    return arity && tc_item(terms, value, 0) == head ? arity : 0;
}

static bool rest_term(const TcTerms *terms, TcTerm term) {
    return tc_arity(terms, term) == 2 && tc_symbol_is(terms, tc_item(terms, term, 0), "@rest");
}

/* Nothing is known about the members of a free name. A value keeps such
 * a collection as one rest, and a match moves it as a whole. */
static TcDecision unknown_rest(TcTerms *terms, const ProgramView *program, TcTerm term, TcTerm payload,
                               bool *unknown, uint64_t *remaining) {
    /* A continuation can accept a collection, possibly abstracted over
     * the ambient scope. Its bound argument has no members until beta
     * reduction supplies it. Keep the splice at that exact occurrence. */
    if (rest_term(terms, term)) {
        TcTerm source = tc_item(terms, term, 1);
        /* A scoped result slot can be filled by a later return. It is
         * still a function of its enclosing binders. Never treat a bare
         * unknown, a ground application or a wrong carrier as a tail. */
        bool applied = false, bound = true;
        while (tc_binder_tag(terms, source) == TC_BINDER_APPLY && tc_arity(terms, source) > 1) {
            uint32_t n = tc_arity(terms, source);
            if (n > 2) applied = true;
            for (uint32_t i = 2; bound && i < n; ++i)
                bound = tc_binder_tag(terms, tc_item(terms, source, i)) == TC_BINDER_INDEX;
            source = tc_item(terms, source, 1);
        }
        if (tc_binder_tag(terms, source) == TC_BINDER_INDEX ||
            (applied && bound && tc_kind(terms, source) == TC_UNKNOWN)) {
            *unknown = true;
            return TC_DECIDED_ADMITTED;
        }
    }
    TcTerm sort = 0;
    TcDecision status = rest_term(terms, term) && tc_builtin_collection_kind(terms, payload) ?
        tc_unknown_sort(terms, program, tc_item(terms, term, 1), &sort, remaining) : TC_DECIDED_ADMITTED;
    *unknown = sort && tc_same_sort(terms, sort, payload);
    return status;
}

static TcTerm pack(TcTerms *terms, const TcTerm *items, uint32_t width, const TcCollectionLaw *law) {
    if (law && width == 1 && law->unit) return law->unit;
    if (width == 2 && rest_term(terms, items[1])) {
        /* An unknown collection is not a member, so its carrier has to
         * stay unless it is a collection of that very carrier. */
        if (!law || law->rest == law->head) return tc_item(terms, items[1], 1);
    } else if (law && law->flatten && width == 2) return items[1];
    return tc_expression(terms, items, width);
}

static TcTerm normalize_application(TcTerms *terms, const TcTerm *items, uint32_t width,
                                     const TcCancellation *law) {
    if (law && width == 2 && items[0] == law->outer && carrier_width(terms, items[1], law->inner) == 2)
        return tc_item(terms, items[1], 1);
    return tc_expression(terms, items, width);
}

/* In a normalized carrier, an empty selection makes the unit and a plural
 * selection keeps the carrier's head. A nested carrier may itself
 * erase a singleton or share this unit, so its written head need
 * not survive the match. */
bool tc_selects_one(const TcTerms *terms, const ProgramView *program,
                    TcTerm pattern, const TcCollectionLaw *law) {
    for (;;) {
        if (pattern == law->unit) return false;
        TcKind kind = tc_kind(terms, pattern);
        if (kind == TC_SYMBOL || kind == TC_STRING || kind == TC_INTEGER || kind == TC_BIG_INTEGER)
            return true;
        if (!tc_arity(terms, pattern)) return false;
        TcTerm head = tc_item(terms, pattern, 0);
        TcKind head_kind = tc_kind(terms, head);
        /* A lambda or a bound index keeps its outer form. Neither can
         * match the unit or a group of members. An application of a
         * pattern variable can still match a whole group. */
        if (head_kind == TC_BINDING) {
            TcBinderTag tag = tc_binder_tag(terms, pattern);
            return tag == TC_BINDER_LAMBDA || tag == TC_BINDER_INDEX;
        }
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
        if (inner->unit && inner->unit != law->unit && tc_arity(terms, pattern) &&
            tc_collection_law(program->collection, program->collections, tc_item(terms, pattern, 0)))
            return false;
    }
}

static bool other_carrier(const TcTerms *terms, const ProgramView *program,
                          TcTerm field, const TcCollectionLaw *law) {
    TcTerm head = tc_arity(terms, field) ? tc_item(terms, field, 0) : 0;
    return head && head != law->head && tc_collection_law(program->collection, program->collections, head);
}

TcMemberMode tc_member_mode(const TcTerms *terms, const ProgramView *program,
                            TcTerm field, const TcCollectionLaw *law) {
    if (!law || (!law->flatten && !law->unit) || tc_selects_one(terms, program, field, law)) return TC_FIXED_MEMBER;
    if (!law->flatten) return TC_OPTIONAL_MEMBER;
    return other_carrier(terms, program, field, law) ? TC_NESTED_MEMBER : TC_MEMBER_GROUP;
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
        uint32_t n = tc_arity(terms, value);
        if (!n) continue;
        TcTerm head = tc_item(terms, value, 0);
        if (head == program->cancellation.outer || tc_builtin_collection_kind(terms, head) ||
            (!tc_ground(terms, head) && tc_sort_tag(terms, head, n)) ||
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

bool tc_collection_has_form(const TcTerms *terms, const ProgramView *program, TcTerm value) {
    uint32_t n = tc_arity(terms, value);
    if (!n) return false;
    TcTerm head = tc_item(terms, value, 0);
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    TcCollectionKind kind = law ? law->kind : tc_builtin_collection_kind(terms, head);
    return kind == TC_BAG || kind == TC_SET || (!tc_ground(terms, head) && tc_sort_tag(terms, head, n)) ||
           (kind == TC_VECTOR && ((law && (law->unit || law->flatten)) ||
            (n > 1 && rest_term(terms, tc_item(terms, value, n - 1)))));
}

/* A variable in constructor position can discover a collection on the
 * subject side. Its members still have the subject's selection laws. */
static bool variable_head(const TcTerms *terms, TcTerm head) {
    if (tc_ground(terms, head)) return false;
    return tc_kind(terms, head) == TC_LOCAL || tc_kind(terms, head) == TC_UNKNOWN ||
           tc_binder_tag(terms, head) == TC_BINDER_APPLY;
}

static TcDecision contains_collection(const TcTerms *terms, const ProgramView *program, TcTerm term,
                                      bool closed, bool bound, uint64_t *remaining) {
    size_t count = 1, capacity = 0;
    TcTerm *todo = grow(NULL, &capacity, count, sizeof(*todo));
    if (!todo) return TC_DECIDED_NO_MEMORY;
    todo[0] = term;
    TcTermMemo seen = {0};
    TcDecision status = TC_DECIDED_DECLINED;
    while (count) {
        TcTerm value = todo[--count];
        uint32_t n = tc_arity(terms, value);
        if (!n || (!closed && tc_ground(terms, value) && !(bound && tc_has_binding(terms, value))) ||
            tc_memo_get(&seen, value)) continue;
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        if (tc_collection_has_form(terms, program, value) ||
            (closed && variable_head(terms, tc_item(terms, value, 0)))) {
            status = TC_DECIDED_ADMITTED;
            break;
        }
        TcTerm *more = n > SIZE_MAX - count ? NULL : grow(todo, &capacity, count + n, sizeof(*more));
        if (more) todo = more;
        if (!more || !tc_memo_put(&seen, value, value)) { status = TC_DECIDED_NO_MEMORY; break; }
        for (uint32_t j = 0; j < n; ++j) todo[count++] = tc_item(terms, value, j);
    }
    free(seen.slots);
    free(todo);
    return status;
}

TcDecision tc_open_collection(const TcTerms *terms, const ProgramView *program, TcTerm term, bool bound,
                              uint64_t *remaining) {
    return contains_collection(terms, program, term, false, bound, remaining);
}

TcDecision tc_collection_pattern(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    uint64_t remaining = UINT64_MAX;
    return contains_collection(terms, program, term, true, false, &remaining);
}

/* Advance the last choice with an alternative. The shorter prefix names
 * the whole remaining search, including choices in nested carriers. */
static bool advance(TcCollectionSearch *search) {
    while (search->length) {
        TcCollectionChoice *choice = &search->choice[search->base + search->length - 1];
        if (++choice->index < choice->count) return true;
        --search->length;
    }
    return false;
}

static bool choose(TcCollectionSearch *search, size_t at, size_t count, size_t *index) {
    if (count == 1) { *index = 0; return true; }
    if (at == search->length) {
        if (at >= SIZE_MAX - search->base) return false;
        TcCollectionChoice *choices = grow(search->choice, &search->capacity,
                                           search->base + at + 1, sizeof(*choices));
        if (!choices) return false;
        search->choice = choices;
        search->choice[search->base + search->length++] = (TcCollectionChoice){0, count};
    }
    *index = search->choice[search->base + at].index;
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
    if (i + 1 >= tc_arity(terms, search->selection)) return TC_DECIDED_DECLINED;
    TcTerm field = tc_item(terms, search->selection, (uint32_t)(i + 1));
    if (tc_kind(terms, field) != TC_INTEGER) return TC_DECIDED_DECLINED;
    int64_t k = tc_value(terms, field);
    if (k < 0 || (uint64_t)k >= count) return TC_DECIDED_DECLINED;
    *index = (size_t)k;
    return TC_DECIDED_ADMITTED;
}

TcTerm tc_collection_choices(TcTerms *terms, const TcCollectionSearch *search) {
    if (search->description) return search->description;
    if (search->selection) return search->selection;
    if (!search->length || search->length >= UINT32_MAX) return 0;
    TcTerm *fields = calloc(search->length + 1, sizeof(*fields));
    if (!fields) return 0;
    fields[0] = tc_symbol(terms, "choose", 6);
    for (size_t i = 0; i < search->length; ++i)
        fields[i + 1] = tc_integer(terms, (int64_t)search->choice[search->base + i].index);
    TcTerm choices = tc_expression(terms, fields, (uint32_t)(search->length + 1));
    free(fields);
    return choices;
}

/* The optional reading names positions before a field consumes them.
 * One carrier is shared by all fields at this level. A disposition is a
 * pair (original slot, 1 for consumption or 2 for selection with retention).
 * The order of nested carriers is the order of the matching walk. */
typedef struct {
    TcTerm *blocks;
    size_t count, capacity;
    TcOpenScope scope;
    size_t binders;
    TcTerm written;
    bool occurrences;
} SelectionReading;

/* Fields in the written rule keep declaration order. A value
 * inserted at a variable can instead be an assembled collection,
 * with its own ordering of fields and of nested occurrences. */
static bool supplied_value(const TcTerms *terms, TcTerm pattern) {
    if (!pattern) return false;
    while (tc_arity(terms, pattern) >= 2 && tc_binder_tag(terms, pattern) == TC_BINDER_APPLY)
        pattern = tc_item(terms, pattern, 1);
    return tc_kind(terms, pattern) == TC_LOCAL || tc_binder_tag(terms, pattern) == TC_BINDER_INDEX;
}

/* A solved input may be a whole group in one presentation and
 * one member in the next. Keep its origin separate from a free
 * pattern variable, which still asks for all partitions. */
static TcTerm field_observation(TcTerms *terms, const SelectionReading *reading, uint32_t i,
                                 TcTerm field, bool rest, bool nested, const char *mode) {
    TcTerm tag = tc_symbol(terms, mode, strlen(mode));
    bool supplied = i < tc_arity(terms, reading->written) && tc_ground(terms, field) &&
                    supplied_value(terms, tc_item(terms, reading->written, i));
    if (supplied) {
        TcTerm parts[] = {tc_symbol(terms, "supplied", 8), tag, tc_integer(terms, rest)};
        return tc_expression(terms, parts, 3);
    }
    /* The branch taken does not determine whether this field constrains
     * an earlier field to one member. Keep its original flexibility. */
    if (nested && reading->occurrences) {
        TcTerm parts[] = {tc_symbol(terms, "nested", 6), tc_integer(terms, rest)};
        return tc_expression(terms, parts, 2);
    }
    return tag;
}

/* A map can give a carrier or a constructor laws that it does not have
 * here. Record which written fields could then stand for a group. The
 * receiver decides whether it flattens, which fields are units and where
 * each surviving occurrence goes. */
static TcTerm lawless_observation(TcTerms *terms, const ProgramView *program, const SelectionReading *reading,
                                  uint32_t i, TcTerm field, TcTerm head, bool rest) {
    TcCollectionLaw flat = {.head = head, .flatten = true};
    TcMemberMode mode = tc_member_mode(terms, program, field, &flat);
    return field_observation(terms, reading, i, field, rest, mode == TC_NESTED_MEMBER,
                             mode == TC_MEMBER_GROUP ? "group" : "member");
}

static TcTerm disposition(TcTerms *terms, uint32_t slot, size_t action) {
    TcTerm items[] = {tc_integer(terms, slot), tc_integer(terms, (int64_t)action)};
    return items[0] && items[1] ? tc_expression(terms, items, 2) : 0;
}

static TcTerm close_members(TcTerms *terms, TcTerm body, size_t binders, TcOpenScope scope) {
    for (size_t n = 0; n < binders; ++n) {
        body = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
        if (!body) return 0;
    }
    return tc_close_premise_scope(terms, body, scope);
}

static bool describe_carrier(TcTerms *terms, SelectionReading *reading, TcTerm *fields, uint32_t end,
                             TcCollectionKind kind) {
    if (reading->count >= UINT32_MAX - 1) return false;
    TcTerm *blocks = grow(reading->blocks, &reading->capacity, reading->count + 2, sizeof(*blocks));
    if (!blocks) return false;
    reading->blocks = blocks;
    /* Keep the actual carrier head. A map can send a child to its
     * unit or to another instance of this head. */
    const char *tag = kind == TC_SET ? "set" : kind == TC_VECTOR ? "vector" :
                      kind == TC_BAG ? "bag" : "ordered";
    fields[0] = tc_symbol(terms, tag, strlen(tag));
    fields[1] = tc_integer(terms, (int64_t)reading->scope.count);
    fields[2] = close_members(terms, fields[2], reading->binders, reading->scope);
    if (!fields[0] || !fields[1] || !fields[2]) return false;
    TcTerm block = tc_expression(terms, fields, end + 2);
    if (!block) return false;
    blocks[++reading->count] = block;
    return true;
}

/* A member of a flattening carrier may itself stand for a subcollection.
 * Vectors split at a boundary, bags partition their occurrences, and sets
 * cover their classes. Leftover members keep their original order. */
static TcDecision group(TcTerms *terms, TcCollectionSearch *search, size_t *choices,
                        TcCollectionKind kind, const TcCollectionLaw *law, TcTerm *members, uint32_t actual,
                        uint32_t *left, TcTerm *selected, uint32_t *size, TcTerm *value,
                        const TcSpelling *labels, TcSpelling *picked, TcTerm *selected_slots,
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
        if (selected_slots) {
            selected_slots[n] = disposition(terms, j - 1, action);
            if (!selected_slots[n]) return TC_DECIDED_NO_MEMORY;
        }
        if (labels) picked[n] = labels[j];
        selected[n++] = members[j];
        if (action == 1) { members[j] = 0; --*left; }
    }
    *value = pack(terms, selected, n, law);
    *size = n - 1;
    return *value ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* The members among the items that are left. In a normalized collection
 * every rest is unknown, and has none to offer to a field of the pattern. */
static uint32_t members_left(const TcTerms *terms, const TcTerm *items, uint32_t actual, uint32_t left) {
    for (uint32_t j = 1; j < actual; ++j)
        if (items[j] && rest_term(terms, items[j])) --left;
    return left;
}

/* A constructor or literal that no value law can add or take away. */
static bool firm(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    TcKind kind = tc_kind(terms, head);
    if (kind != TC_SYMBOL && kind != TC_STRING && kind != TC_INTEGER) return false;
    if (head == program->cancellation.outer || tc_clause_sequence(terms, head) ||
        (kind != TC_STRING && tc_builtin_collection_kind(terms, head))) return false;
    return !tc_collection_law(program->collection, program->collections, head);
}

TcTerm tc_rigid_head(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    if (tc_binder_tag(terms, term) != TC_SYNTAX) return 0;
    TcTerm head = tc_arity(terms, term) ? tc_item(terms, term, 0) : term;
    if (head == terms->quote_head || head == terms->drop_head) return 0;
    return firm(terms, program, head) ? head : 0;
}

/* Corresponding lambda bodies have the same bound index in scope. An
 * application, a collection or an unvisited part leaves the question open. */
static bool never_meet(const TcTerms *terms, const ProgramView *program, TcTerm left, TcTerm right, uint32_t *parts) {
    enum { ENOUGH = 64 };
    if (left == right || ++*parts > ENOUGH || tc_kind(terms, left) == TC_LOCAL || tc_kind(terms, right) == TC_LOCAL ||
        tc_kind(terms, left) == TC_UNKNOWN || tc_kind(terms, right) == TC_UNKNOWN) return false;
    uint32_t n = tc_arity(terms, left), m = tc_arity(terms, right);
    TcBinderTag tag = tc_binder_tag(terms, left);
    if (tag != tc_binder_tag(terms, right)) return false;
    if (tag == TC_BINDER_LAMBDA && n == 2 && m == 2)
        return never_meet(terms, program, tc_item(terms, left, 1), tc_item(terms, right, 1), parts);
    if (tag != TC_SYNTAX) return false;
    TcTerm head = n ? tc_item(terms, left, 0) : left, other = m ? tc_item(terms, right, 0) : right;
    if (!firm(terms, program, head) || !firm(terms, program, other)) return false;
    if (head != other || n != m) return true;
    for (uint32_t i = 1; i < n && *parts < ENOUGH; ++i)
        if (never_meet(terms, program, tc_item(terms, left, i), tc_item(terms, right, i), parts)) return true;
    return false;
}

bool tc_rigid_clash(const TcTerms *terms, const ProgramView *program, TcTerm a, TcTerm b) {
    uint32_t parts = 0;
    return !terms->digits && !terms->norm_count && never_meet(terms, program, a, b, &parts);
}

/* Whether field I of a collection pattern can take MEMBER beside what the fields before it took. An unknown that stands
 * directly in two fields has one value. */
static bool can_take(const TcTerms *terms, const ProgramView *program, TcTerm pattern, const TcTerm *aligned, uint32_t i,
                     TcTerm member) {
    uint32_t parts = 0, n;
    TcTerm field = tc_item(terms, pattern, i);
    if (never_meet(terms, program, field, member, &parts)) return false;
    if (!(n = tc_arity(terms, field)) || n != tc_arity(terms, member) || tc_item(terms, field, 0) != tc_item(terms, member, 0) ||
        !firm(terms, program, tc_item(terms, field, 0))) return true;
    for (uint32_t a = 1; a < n; ++a) {
        TcTerm unknown = tc_item(terms, field, a);
        for (uint32_t k = 1; tc_kind(terms, unknown) == TC_LOCAL && k < i; ++k) {
            TcTerm before = tc_item(terms, pattern, k);
            uint32_t m = tc_arity(terms, before);
            if (!m || m != tc_arity(terms, aligned[k]) || tc_item(terms, before, 0) != tc_item(terms, aligned[k], 0) ||
                !firm(terms, program, tc_item(terms, before, 0))) continue;
            for (uint32_t b = 1; b < m; ++b)
                if (tc_item(terms, before, b) == unknown &&
                    never_meet(terms, program, tc_item(terms, aligned[k], b), tc_item(terms, member, a), &parts)) return false;
        }
    }
    return true;
}

/* Arrange the selected terms beside the wrapped residual. This is a
 * transient matching value. It is never put into the surrounding store.
 * An unknown subject is a collection of this carrier with a parameter in
 * the place of all its members. */
static TcDecision align_carrier(TcTerms *terms, TcCollectionSearch *search, size_t *choices,
                                const ProgramView *program, TcTerm pattern, TcTerm subject, TcTerm head,
                                TcCollectionKind kind,
                                const TcCollectionLaw *law, TcTerm subject_sort, bool unknown,
                                TcTerm *view, TcSpelling *style, SelectionReading *reading, uint64_t *remaining) {
    if (unknown) {
        TcTerm items[] = {tc_symbol(terms, "@rest", 5), subject};
        subject = items[0] ? tc_expression(terms, items, 2) : 0;
        if (!subject) return TC_DECIDED_NO_MEMORY;
        TcSpelling names[] = {0, *style};
        if (*style) *style = tc_spell(terms, 0, NULL, 0, names, 2);
    }
    uint32_t arity = tc_length(terms, pattern), packed = carrier_width(terms, subject, head);
    bool empty = law && subject == law->unit;
    if (!packed && !empty && !unknown) {
        if (!law || !law->flatten || (law->sort && subject_sort && law->sort != subject_sort))
            return TC_DECIDED_DECLINED;
        search->needs_formation |= law->sort && !subject_sort;
    }
    uint32_t actual = packed ? packed : empty ? 1 : 2;
    bool has_rest = arity > 1 && rest_term(terms, tc_item(terms, pattern, arity - 1));
    uint32_t end = arity - (uint32_t)has_rest;
    size_t start = *choices;
    if (reading && end > UINT32_MAX - 2) return TC_DECIDED_NO_MEMORY;
    TcTerm *fields = reading ? calloc((size_t)end + 2, sizeof(*fields)) : NULL;
    TcTerm *slots = reading ? calloc(actual, sizeof(*slots)) : NULL;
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
    if (!members || !aligned || (reading && (!fields || !slots)) || (flatten && !selected_group) ||
        (*style && (!labels || !names || (flatten && !picked)))) goto done;
    if (selected_group) selected_group[0] = head;
    for (uint32_t i = 1; i < actual; ++i) {
        members[i] = packed ? tc_item(terms, subject, i) : subject;
        if (labels) labels[i] = packed ? tc_spell_child(terms, *style, i) : *style;
    }
    if (fields) {
        members[0] = head;
        fields[2] = tc_expression(terms, members, actual);
        if (!fields[2]) goto done;
    }
    aligned[0] = head;
    uint32_t left = actual - 1;
    /* From this field on each field of a set takes one member. */
    uint32_t single = end;
    if (kind == TC_SET && !has_rest)
        while (single > 1 && tc_member_mode(terms, program, tc_item(terms, pattern, single - 1), law) == TC_FIXED_MEMBER)
            --single;
    for (uint32_t i = 1; i < end; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        if (i >= single && left > end - i) { status = TC_DECIDED_DECLINED; goto done; }
        TcTerm field = tc_item(terms, pattern, i);
        if (rest_term(terms, field) && tc_ground(terms, field)) {
            /* A premise can repeat a rest found before. Only the same
             * rest is known to have the same members. */
            uint32_t j = 1;
            while (j < actual && members[j] != field && (kind != TC_VECTOR || !members[j])) ++j;
            if (j == actual || members[j] != field) { status = TC_DECIDED_DECLINED; goto done; }
            size_t retain = 0;
            status = kind == TC_SET ? member_choice(terms, search, choices, 2, &retain) : TC_DECIDED_ADMITTED;
            if (status != TC_DECIDED_ADMITTED) goto done;
            aligned[i] = field;
            if (fields) {
                TcTerm one[] = {field_observation(terms, reading, i, field, has_rest, false, "member"),
                                disposition(terms, j - 1, retain ? 2 : 1)};
                fields[i + 2] = one[0] && one[1] ? tc_expression(terms, one, 2) : 0;
                if (!fields[i + 2]) { status = TC_DECIDED_NO_MEMORY; goto done; }
            }
            if (names) names[i] = labels[j];
            if (!retain) { members[j] = 0; --left; }
            continue;
        }
        TcMemberMode mode = tc_member_mode(terms, program, field, law);
        bool optional = mode == TC_OPTIONAL_MEMBER;
        bool flexible = mode == TC_MEMBER_GROUP || mode == TC_NESTED_MEMBER;
        bool nested = mode == TC_NESTED_MEMBER;
        uint32_t known = members_left(terms, members, actual, left);
        /* If all remaining fields must consume a member each, their
         * width determines this field's share in a vector or bag. */
        if (nested && !has_rest && known == left && left == end - i && kind != TC_SET) {
            uint32_t j = i + 1;
            while (j < end && tc_selects_one(terms, program, tc_item(terms, pattern, j), law)) ++j;
            if (j == end) flexible = false;
        }
        size_t selected = 0;
        bool split = false;
        if ((!flexible || nested) && (optional || (kind != TC_VECTOR && known))) {
            size_t alternatives = kind == TC_VECTOR ? known != 0 : known, skipped = 0;
            /* A member that the pattern knows takes its own copy. */
            if (search->by_value && kind != TC_VECTOR && !flexible && !optional &&
                tc_ground(terms, field) && !tc_has_binding(terms, field)) {
                uint32_t j = 1;
                for (; j < actual && members[j] != field; ++j)
                    skipped += members[j] && !rest_term(terms, members[j]);
                if (j == actual) { status = TC_DECIDED_DECLINED; goto done; }
                alternatives = 1;
            }
            if (kind == TC_SET) {
                if (alternatives > SIZE_MAX / 2) goto done;
                alternatives *= 2;
            }
            /* Retain each single-member address. The extra branch
             * selects an empty or plural group, never another copy
             * of a single-member proof. For an optional field it is
             * the unit, which is no member. */
            split = flexible && alternatives > 1;
            status = member_choice(terms, search, choices, alternatives + (split || optional), &selected);
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (split && selected != alternatives) flexible = false;
            if (optional && selected == alternatives) {
                aligned[i] = law->unit;
                if (fields) {
                    TcTerm none = field_observation(terms, reading, i, field, has_rest,
                                                    other_carrier(terms, program, field, law), "optional");
                    fields[i + 2] = none ? tc_expression(terms, &none, 1) : 0;
                    if (!fields[i + 2]) { status = TC_DECIDED_NO_MEMORY; goto done; }
                }
                continue;
            }
            selected += kind == TC_SET ? 2 * skipped : skipped;
        }
        if (flexible) {
            uint32_t size;
            status = group(terms, search, choices, kind, law, members, actual, &left,
                           selected_group, &size, &aligned[i], labels, picked, slots, remaining);
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (split && size == 1 && !rest_term(terms, selected_group[1])) {
                status = TC_DECIDED_DECLINED;
                goto done;
            }
            if (fields) {
                slots[0] = field_observation(terms, reading, i, field, has_rest, nested, split ? "nested" : "group");
                if (!slots[0]) goto done;
                fields[i + 2] = tc_expression(terms, slots, size + 1);
                if (!fields[i + 2]) { status = TC_DECIDED_NO_MEMORY; goto done; }
            }
            if (names && size)
                names[i] = size == 1 ? picked[1] : tc_spell(terms, 0, NULL, 0, picked, size + 1);
            continue;
        }
        if (!known) { status = TC_DECIDED_DECLINED; goto done; }
        if (mode == TC_FIXED_MEMBER && kind != TC_VECTOR && !search->by_value) {
            /* The choice made last is that of this field. Go on to the next member that it can take, as the search
             * would do view by view. */
            TcCollectionChoice *last = search->selection || known * (kind == TC_SET ? 2 : 1) == 1 ? NULL :
                &search->choice[*choices - 1];
            size_t each = kind == TC_SET ? 2 : 1, place = selected / each, at = 0;
            uint32_t j = 1;
            for (; j < actual; ++j) {
                if (!members[j] || rest_term(terms, members[j]) || at++ < place) continue;
                if (can_take(terms, program, pattern, aligned, i, members[j])) break;
                if (!last) j = actual - 1;
            }
            if (j == actual) {
                if (last) last->index = last->count - 1;
                status = TC_DECIDED_DECLINED;
                goto done;
            }
            if (at - 1 != place) last->index = selected = (at - 1) * each;
        }
        bool retain = kind == TC_SET && selected % 2 != 0;
        if (kind == TC_SET) selected /= 2;
        for (uint32_t j = 1; j < actual; ++j) {
            if (!members[j]) continue;
            if (rest_term(terms, members[j])) {
                if (kind != TC_VECTOR) continue;
                status = TC_DECIDED_DECLINED;
                goto done;
            }
            if (selected) { --selected; continue; }
            aligned[i] = members[j];
            if (fields) {
                TcTerm role = !law || (!law->flatten && !law->unit) ?
                    lawless_observation(terms, program, reading, i, field, head, has_rest) :
                    field_observation(terms, reading, i, field, has_rest,
                                      nested || (optional && other_carrier(terms, program, field, law)),
                                      optional ? "optional" : "member");
                TcTerm one[] = {role, disposition(terms, j - 1, retain ? 2 : 1)};
                fields[i + 2] = one[0] && one[1] ? tc_expression(terms, one, 2) : 0;
                if (!fields[i + 2]) { status = TC_DECIDED_NO_MEMORY; goto done; }
            }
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
        bool whole = n == 2 && rest_term(terms, members[1]);
        TcTerm residual = whole ? tc_item(terms, members[1], 1) : tc_expression(terms, members, n);
        TcTerm marker = tc_item(terms, tc_item(terms, pattern, end), 0);
        TcTerm args[2] = {marker, residual};
        aligned[end] = residual ? tc_expression(terms, args, 2) : 0;
        if (!aligned[end]) goto done;
        if (names) {
            TcSpelling rest[] = {0, whole ? tc_spell_child(terms, labels[1], 1) :
                                            tc_spell(terms, 0, NULL, 0, labels, n)};
            names[end] = tc_spell(terms, 0, NULL, 0, rest, 2);
        }
    }
    /* A forced choice can acquire a digit after a change of presentation.
     * Preserve its position for the map even when replay needs no digit. */
    if (reading && (start != *choices || (reading->occurrences && end > 1)) &&
        !describe_carrier(terms, reading, fields, end, kind)) goto done;
    *view = tc_expression(terms, aligned, arity);
    if (names) *style = tc_spell(terms, 0, NULL, 0, names, arity);
    if (*view && !terms->failed) status = TC_DECIDED_ADMITTED;
done:
    free(labels);
    free(names);
    free(fields);
    free(slots);
    free(picked);
    free(selected_group);
    free(aligned);
    free(members);
    return status;
}

/* The contribution of a single normalized value to this carrier.
 * An ordinary child contributes itself. The unit contributes nothing.
 * A nested application of the same flat head contributes its children. */
TcMemberSpan tc_member_span(const TcTerms *terms, const TcCollectionLaw *law, TcTerm child) {
    if (law && child == law->unit) return (TcMemberSpan){0};
    uint32_t width = law && law->flatten ? carrier_width(terms, child, law->head) : 0;
    return width ? (TcMemberSpan){width - 1, true} : (TcMemberSpan){1, false};
}

/* Members stand in the order of terms, and the unknown rests after them.
 * The place of either in a vector is its own. */
static TcDecision assemble(TcTerms *terms, const ProgramView *program, const TcTerm *children, uint32_t arity,
                           TcCollectionKind kind, bool splice, const TcCollectionLaw *law,
                           TcTerm *value, uint64_t *remaining) {
    size_t capacity = arity;
    TcTerm *items = calloc(capacity, sizeof(*items));
    if (!items) return TC_DECIDED_NO_MEMORY;
    TcTerm head = children[0];
    items[0] = head;
    uint32_t n = 1;
    bool unknown = false;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 1; i < arity; ++i) {
        TcTerm child = children[i], payload = law ? law->rest : head;
        bool stays;
        status = unknown_rest(terms, program, child, payload, &stays, remaining);
        if (status != TC_DECIDED_ADMITTED) goto done;
        bool rest = rest_term(terms, child) && !stays;
        if (rest && !splice) { status = TC_DECIDED_DECLINED; goto done; }
        status = TC_DECIDED_NO_MEMORY;
        if (rest) child = tc_item(terms, child, 1);
        TcMemberSpan span = tc_member_span(terms, law, child);
        if (rest) {
            uint32_t width = carrier_width(terms, child, payload);
            if (width) span = (TcMemberSpan){width - 1, true};
            else if (!law || payload != head || (!law->flatten && child != law->unit)) {
                status = TC_DECIDED_DECLINED;
                goto done;
            }
        }
        if (rest && law && child == law->unit) continue;
        uint32_t added = span.count;
        if (added > UINT32_MAX - n) goto done;
        if (added > *remaining) { *remaining = 0; status = TC_DECIDED_INTERRUPTED; goto done; }
        *remaining -= added;
        TcTerm *grown = grow(items, &capacity, (size_t)n + added, sizeof(*grown));
        if (!grown) goto done;
        items = grown;
        if (span.splice) {
            for (uint32_t j = 0; j < added; ++j) items[n++] = tc_item(terms, child, j + 1);
        } else if (added) items[n++] = child;
        unknown |= added && rest_term(terms, items[n - 1]);
    }
    uint32_t known = n;
    if (unknown && kind != TC_VECTOR) {
        known = 1;
        for (uint32_t i = 1; i < n; ++i) {
            TcTerm item = items[i];
            if (rest_term(terms, item)) continue;
            items[i] = items[known];
            items[known++] = item;
        }
    }
    bool ok = kind == TC_VECTOR || (tc_sort_terms(terms, items + 1, known - 1) &&
                                    (known == n || tc_sort_terms(terms, items + known, n - known)));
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

/* Ask for the ordered argument positions of selected constructors.
 * This only records the successful match. No alternatives are added
 * to the source rule. */
static bool observe_arguments(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    TcTerm fields = program->proof_constructors;
    for (uint32_t i = 1, n = tc_arity(terms, fields); i < n; ++i)
        if (head == tc_item(terms, fields, i)) return true;
    return false;
}

/* A map can assemble these arguments as a carrier. */
static bool describe_arguments(TcTerms *terms, const ProgramView *program, SelectionReading *reading,
                               TcTerm pattern, TcTerm subject, uint32_t arity) {
    if (arity > UINT32_MAX - 2) return false;
    TcTerm *fields = calloc((size_t)arity + 2, sizeof(*fields));
    if (!fields) return false;
    fields[2] = subject;
    for (uint32_t i = 1; i < arity; ++i) {
        TcTerm slot[] = {lawless_observation(terms, program, reading, i, tc_item(terms, pattern, i),
                                             tc_item(terms, pattern, 0), false), disposition(terms, i - 1, 1)};
        fields[i + 2] = slot[0] && slot[1] ? tc_expression(terms, slot, 2) : 0;
        if (!fields[i + 2]) { free(fields); return false; }
    }
    bool ok = describe_carrier(terms, reading, fields, arity, TC_NOT_COLLECTION);
    free(fields);
    return ok;
}

static bool collection_pattern(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    TcCollectionKind kind = law ? law->kind : tc_builtin_collection_kind(terms, head);
    return kind != TC_NOT_COLLECTION || observe_arguments(terms, program, head);
}

/* Block order follows the pattern, even when the subject is a
 * permutation of it. Retain the constructor ports so a change of
 * argument order can permute whole blocks, including nested ones. */
static TcTerm locate_block(TcTerms *terms, const ProgramView *program, const CollectionFrame *stack,
                           size_t depth, TcTerm written, TcTerm pattern, TcOpenScope scope, TcTerm block) {
    if (depth >= UINT32_MAX) return 0;
    TcTerm *path = depth ? calloc(depth + 1, sizeof(*path)) : NULL;
    if (depth && !path) return 0;
    if (depth) path[0] = tc_symbol(terms, "ports", 5);
    bool supplied = false;
    size_t binders = 0;
    for (size_t i = 0; i < depth; ++i) {
        uint32_t item = stack[i].next;
        TcTerm parent = stack[i].pattern;
        TcTerm head = tc_item(terms, parent, 0);
        supplied = supplied || supplied_value(terms, written);
        if (item && supplied && collection_pattern(terms, program, head)) {
            TcTerm order[] = {tc_symbol(terms, "element", 7), tc_integer(terms, (int64_t)scope.count),
                              close_members(terms, parent, binders, scope), tc_integer(terms, item - 1)};
            path[i + 1] = order[2] ? tc_expression(terms, order, 4) : 0;
        } else if (item && tc_kind(terms, head) == TC_STRING) {
            TcTerm port[] = {tc_symbol(terms, "field", 5), head, tc_integer(terms, item - 1)};
            path[i + 1] = tc_expression(terms, port, 3);
        } else path[i + 1] = tc_integer(terms, item);
        if (!path[i + 1]) { free(path); return 0; }
        if (tc_binder_tag(terms, parent) == TC_BINDER_LAMBDA) ++binders;
        written = item < tc_arity(terms, written) ? tc_item(terms, written, item) : 0;
    }
    if ((supplied || supplied_value(terms, written)) &&
        collection_pattern(terms, program, tc_item(terms, pattern, 0))) {
        TcTerm instance[] = {tc_symbol(terms, "instance", 8), tc_integer(terms, (int64_t)scope.count),
                             close_members(terms, pattern, binders, scope), block};
        block = instance[2] ? tc_expression(terms, instance, 4) : 0;
    }
    if (!depth) return block;
    TcTerm route = tc_expression(terms, path, (uint32_t)depth + 1);
    free(path);
    TcTerm wrapped[] = {tc_symbol(terms, "within", 6), route, block};
    return route && block ? tc_expression(terms, wrapped, 3) : 0;
}

/* A flattened singleton has lost its collection head. For a bound
 * occurrence recover its domain from the enclosing declarations. Two
 * occurrences of ^0 can live under different binders in the same term. */
static TcDecision bound_member_sort(TcTerms *terms, const ProgramView *program,
                                    const CollectionFrame *stack, size_t depth,
                                    TcTerm root, TcTerm value, TcTerm *sort, uint64_t *remaining) {
    TcTerm index = tc_item(terms, value, 1);
    if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0 ||
        tc_value(terms, index) >= UINT32_MAX) return TC_DECIDED_DECLINED;
    uint32_t rank = (uint32_t)tc_value(terms, index), skip = rank;
    size_t end = depth;
    while (end) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        const CollectionFrame *frame = &stack[end - 1];
        if (frame->next == 1 && tc_binder_tag(terms, frame->subject) == TC_BINDER_LAMBDA) {
            if (!skip) break;
            --skip;
        }
        --end;
    }
    if (!end) return TC_DECIDED_ADMITTED;
    TcTerm type = root;
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < end; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm parent = stack[i].subject, head = tc_item(terms, parent, 0);
        uint32_t item = stack[i].next;
        if (!item) { type = 0; continue; }
        if (tc_binder_tag(terms, parent) == TC_BINDER_LAMBDA) {
            TcTerm domain = 0, range = 0;
            if (type) status = tc_function_scope(terms, &binder, type, 0, &domain, &range, remaining);
            if (status == TC_DECIDED_ADMITTED && i + 1 == end && domain) {
                if (!binder) binder = tc_binder_new(terms);
                *sort = binder ? tc_binder_shift(binder, domain, rank + 1) : 0;
                if (!*sort) status = TC_DECIDED_NO_MEMORY;
            }
            type = range;
        } else if (item == 2 && tc_symbol_is(terms, head, "@bind")) {
            if (type) status = tc_block_type(terms, type, parent, &type, remaining);
        } else {
            const TcConstructor *ctor = tc_constructor(program, head);
            if (ctor && ctor->dependent)
                status = tc_constructor_type_at(terms, ctor, parent, item - 1, &type, remaining);
            else {
                const TcContextPort *port = tc_port(program, head, item - 1, true);
                type = port ? port->sort : tc_element_sort(terms, program, head);
            }
        }
        if (status == TC_DECIDED_DECLINED) { type = 0; status = TC_DECIDED_ADMITTED; }
        if (status != TC_DECIDED_ADMITTED) break;
    }
    tc_binder_free(binder);
    return status;
}

/* Follow a native application to its head, then instantiate each
 * successive domain in the same scope as formation. A flexible head
 * with no known type leaves the branch unresolved. */
static TcDecision member_sort(TcTerms *terms, const ProgramView *program,
                              const CollectionFrame *stack, size_t depth, TcTerm root,
                              TcOpenScope scope, TcTerm value, TcTerm *sort, uint64_t *remaining) {
    TcTerm *spines = NULL;
    size_t count = 0, capacity = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    TcBinder *binder = NULL;
    while (tc_binder_tag(terms, value) == TC_BINDER_APPLY && tc_arity(terms, value) >= 2) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm *next = grow(spines, &capacity, count + 1, sizeof(*spines));
        if (!next) { status = TC_DECIDED_NO_MEMORY; goto done; }
        spines = next;
        spines[count++] = value;
        value = tc_item(terms, value, 1);
    }
    *sort = tc_formation_sort(terms, program, value, scope.name, scope.count, remaining);
    if (!*sort && tc_arity(terms, value) == 2 && tc_binder_tag(terms, value) == TC_BINDER_INDEX)
        status = bound_member_sort(terms, program, stack, depth, root, value, sort, remaining);
    while (count && *sort && status == TC_DECIDED_ADMITTED) {
        TcTerm spine = spines[--count];
        uint32_t n = tc_length(terms, spine);
        for (uint32_t i = 2; i < n; ++i) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
            --*remaining;
            TcTerm domain;
            status = tc_function_scope(terms, &binder, *sort, tc_item(terms, spine, i), &domain, sort, remaining);
            if (status != TC_DECIDED_ADMITTED) goto done;
        }
    }
done:
    tc_binder_free(binder);
    free(spines);
    return status;
}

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
    for (uint32_t i = 1; i < tc_arity(terms, source); ++i) {
        TcTerm raw = tc_item(terms, source, i);
        TcSpelling child = tc_spell_child(terms, style, i);
        bool rest = rest_term(terms, raw);
        if (rest) {
            raw = tc_item(terms, raw, 1);
            child = tc_spell_child(terms, child, 1);
        }
        TcTerm item = image_of(a, raw);
        /* An unknown rest is itself an item of the collection. */
        bool kept = rest && rest_term(terms, member) && tc_item(terms, member, 1) == item;
        if (item == member || kept) {
            if (!*copy) {
                *out = assembly_names(terms, a, raw, child, item);
                TcSpelling names[] = {0, *out};
                if (kept && *out) *out = tc_spell(terms, 0, NULL, 0, names, 2);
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
    uint32_t m = tc_arity(terms, from), n = tc_arity(terms, to);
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

/* In the absence of declared value laws the only non-identity cases
 * are built-in carriers. On a closed subtree without one, reassembly
 * interns the same children under the same head, in either splice mode. */
static bool plain_syntax(const TcTerms *terms, TcTermFacts *facts, TcTerm subject) {
    const TcTermFact *known = tc_term_fact(facts, subject);
    if (known && known->syntax) return known->syntax == TC_PLAIN_SYNTAX;
    uint32_t *stack = NULL;
    size_t depth = 0, capacity = 0;
    bool kept = tc_push_u32(realloc, &stack, &depth, &capacity, subject);
    while (kept && depth) {
        TcTerm term = stack[depth - 1];
        TcTermFact *fact = tc_new_term_fact(facts, term);
        if (!fact) break;
        if (fact->syntax) { --depth; continue; }
        if (tc_is_number(terms, term)) {
            fact->syntax = plain_digits(terms, NULL) ? TC_PLAIN_SYNTAX : TC_OTHER_SYNTAX;
            continue;
        }
        const TcNode *node = &terms->node[term];
        const TcTerm *part = terms->item + node->start;
        bool plain = node->ground && !node->binding && tc_binder_tag(terms, term) == TC_SYNTAX &&
                     !tc_free_name(terms, term) && !tc_symbol_is(terms, part[0], "@bind") &&
                     tc_builtin_collection_kind(terms, part[0]) == TC_NOT_COLLECTION;
        size_t parts = depth;
        for (uint32_t i = 0; plain && kept && i < node->length; ++i) {
            if (!tc_arity(terms, part[i])) continue;
            const TcTermFact *below = tc_term_fact(facts, part[i]);
            if (below && below->syntax) plain = below->syntax == TC_PLAIN_SYNTAX;
            else kept = tc_push_u32(realloc, &stack, &depth, &capacity, part[i]);
        }
        if (!kept || (plain && depth > parts)) continue;
        fact->syntax = plain ? TC_PLAIN_SYNTAX : TC_OTHER_SYNTAX;
        depth = parts - 1;
    }
    free(stack);
    known = tc_term_fact(facts, subject);
    return known && known->syntax == TC_PLAIN_SYNTAX;
}

/* The record of a normal form stands on the records of all its parts. */
static void keep_normal(const TcTerms *terms, TcTermFacts *facts, TcTerm term, bool carrier, bool numbers, uint8_t laws) {
    for (uint32_t i = carrier; i < tc_length(terms, term); ++i) {
        TcTerm part = tc_item(terms, term, i);
        if (!tc_arity(terms, part) || (numbers && tc_is_number(terms, part))) continue;
        const TcTermFact *known = tc_term_fact(facts, part);
        if (!known || !(known->normal & laws)) return;
    }
    TcTermFact *fact = tc_new_term_fact(facts, term);
    if (fact) fact->normal |= laws;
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
    SelectionReading reading = {.scope = {opened,openings},
        .occurrences = program->proof_occurrences || program->proof_constructors};
    /* Occurrence readings include choices inferred from a compact proof.
     * With selections alone, only describe the choices the caller supplied. */
    bool describe = search && program->proof_selections && (search->selection || reading.occurrences);
    if (search) {
        search->needs_formation = false;
        search->description = 0;
    }
    CollectionFrame *stack = NULL;
    TcTerm *items = NULL;
    size_t depth = 0, capacity = 0, children = 0, item_cap = 0, choices = 0;
    TcTerm result = 0;
    /* Value assembly is independent of the path. Carrier choices in a
     * pattern belong to individual occurrences, even on a shared term. */
    TcTermMemo assembled = {0};
    TcTermFacts *facts = search ? NULL : tc_term_facts(terms, program);
    bool replay = program->items_before && !program->collections &&
                  !program->cancellation.outer && !program->cancellation.inner;
    TcTermFacts *normal = replay ? NULL : facts;
    bool numbers = !search && plain_digits(terms, program); /* a number is one term */
    uint8_t laws = program->cancellation.outer ? TC_NORMAL_WITH_CANCELLATION : TC_NORMAL_BY_LAWS;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    for (;;) {
        if (subject) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            uint32_t arity = tc_arity(terms, subject);
            if (!search && arity) {
                const TcTermFact *known = tc_term_fact(normal, subject);
                result = numbers && tc_is_number(terms, subject) ? subject : tc_memo_get(&assembled, subject);
                if (!result && known && (known->normal & laws)) {
                    result = subject;
                } else if (!result && replay && terms->node[subject].start < program->items_before &&
                           plain_syntax(terms, facts, subject)) result = subject;
                if (result) {
                    subject = 0;
                    continue;
                }
            } else if (search && search->by_value && tc_ground(terms, pattern)) {
                result = subject;
                subject = 0;
                continue;
            }
            TcTerm head = arity ? tc_item(terms, subject, 0) : 0;
            const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
            TcCollectionKind kind = search ? TC_NOT_COLLECTION : law ? law->kind : tc_builtin_collection_kind(terms, head);
            bool descend = !search;
            if (search && tc_arity(terms, pattern)) {
                TcTerm written = tc_item(terms, pattern, 0);
                const TcCollectionLaw *pattern_law = tc_collection_law(program->collection, program->collections, written);
                TcCollectionKind selected = pattern_law ? pattern_law->kind : tc_builtin_collection_kind(terms, written);
                bool inferred = selected == TC_NOT_COLLECTION && arity && variable_head(terms, written) &&
                                tc_collection_has_form(terms, program, subject);
                if (inferred) {
                    pattern_law = law;
                    selected = law ? law->kind : tc_builtin_collection_kind(terms, head);
                }
                bool ordered = describe && selected == TC_NOT_COLLECTION && arity > 1 &&
                               head == written && arity == tc_length(terms, pattern) &&
                               observe_arguments(terms, program, written);
                size_t recorded = reading.count;
                if (ordered || (describe && selected != TC_NOT_COLLECTION)) {
                    TcTerm path = search->pattern;
                    for (size_t j = 0; path && j < depth; ++j) {
                        uint32_t port = stack[j].next;
                        path = !supplied_value(terms, path) && port < tc_arity(terms, path) ?
                            tc_item(terms, path, port) : 0;
                    }
                    reading.written = supplied_value(terms, path) ? 0 : path;
                }
                if (selected != TC_NOT_COLLECTION) {
                    /* The element index may be a pattern. Partition the
                     * actual carrier, keeping its entire head in the view
                     * and in any remainder. The regular matcher then
                     * checks the index with the other occurrences. */
                    TcTerm carrier = inferred ? head : written;
                    bool open = !inferred && !pattern_law && tc_arity(terms, written) == 2 && !tc_ground(terms, written);
                    TcTerm unknown = 0;
                    status = arity ? tc_unknown_sort(terms, program, subject, &unknown, remaining) : TC_DECIDED_ADMITTED;
                    if (status != TC_DECIDED_ADMITTED) break;
                    if (unknown && (tc_builtin_collection_kind(terms, unknown) != selected ||
                                    !(open || tc_same_sort(terms, unknown, written)))) unknown = 0;
                    if (unknown) carrier = unknown;
                    else if (open && tc_arity(terms, head) == 2 && selected == tc_builtin_collection_kind(terms, head))
                        carrier = head;
                    TcTerm sort = 0;
                    if (pattern_law && pattern_law->sort && head != written &&
                        pattern_law->flatten && subject != pattern_law->unit) {
                        status = member_sort(terms, program, stack, depth, search->source_sort,
                                             (TcOpenScope){opened,openings}, subject, &sort, remaining);
                        if (status != TC_DECIDED_ADMITTED) break;
                    }
                    status = align_carrier(terms, search, &choices, program, pattern, subject, carrier,
                                           selected, pattern_law, sort, unknown != 0, &subject, &style,
                                           describe ? &reading : NULL, remaining);
                    if (status != TC_DECIDED_ADMITTED) break;
                    arity = tc_length(terms, subject);
                    head = carrier;
                } else if (ordered && !describe_arguments(terms, program, &reading, pattern, subject, arity)) {
                    status = TC_DECIDED_NO_MEMORY;
                    break;
                }
                if (reading.count > recorded) {
                    TcTerm *block = &reading.blocks[reading.count];
                    *block = locate_block(terms, program, stack, depth, search->pattern,
                                          pattern, reading.scope, *block);
                    if (!*block) { status = TC_DECIDED_NO_MEMORY; break; }
                }
                /* Forms that bind differently have no common parts. In
                 * particular, the number of a bound variable is not one. */
                TcBinderTag binder = tc_binder_tag(terms, pattern);
                descend = arity == tc_length(terms, pattern) && binder == tc_binder_tag(terms, subject) &&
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
                TcTerm written = search ? tc_item(terms, pattern, 0) : 0;
                TcTerm tag = tc_tagged_head(terms, head, arity, written);
                if (!tag) break;
                uint32_t first = kind == TC_NOT_COLLECTION && tag == head ? 0 : 1;
                items[children] = tag;
                /* The head bypasses the child loop for collection and
                 * tagged views. Its spelling still occupies port zero. */
                if (style && first)
                    labels[children] = tag == head ? tc_spell_child(terms, style, 0) : 0;
                if (first == arity) {
                    result = pack(terms, items + children, arity, law);
                    if (!result) break;
                    if (normal && result == subject) keep_normal(terms, normal, result, true, numbers, laws);
                } else {
                    stack[depth++] = (CollectionFrame){pattern, subject, children, first, arity, law, kind, style};
                    if (describe && tc_binder_tag(terms, subject) == TC_BINDER_LAMBDA) ++reading.binders;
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
                status = assemble(terms, program, arguments, frame->arity, frame->kind, splice,
                                  frame->law, &result, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if (frame->names)
                style = tc_spell_like(terms, 0, frame->names, labels + frame->offset, frame->arity);
            if (!search && depth > 1) tc_memo_put(&assembled, frame->subject, result);
            /* What a rest contains depends on the parameters of the question. */
            if (normal && result == frame->subject && !rest_term(terms, result))
                keep_normal(terms, normal, result, frame->kind != TC_NOT_COLLECTION, numbers, laws);
            children = frame->offset;
            if (describe && tc_binder_tag(terms, frame->subject) == TC_BINDER_LAMBDA) --reading.binders;
            --depth;
            subject = 0;
        }
    }
    if (search && choices < search->length) search->length = choices;
    if (search && search->selection && status == TC_DECIDED_ADMITTED &&
        (!choices || choices + 1 != tc_arity(terms, search->selection)))
        status = TC_DECIDED_DECLINED;
    if (describe && (choices || reading.count) && status == TC_DECIDED_ADMITTED) {
        if (!reading.count) status = TC_DECIDED_DECLINED;
        else {
            reading.blocks[0] = tc_symbol(terms, "positions", 9);
            TcTerm data = tc_expression(terms, reading.blocks, (uint32_t)reading.count + 1);
            TcTerm form[] = {tc_symbol(terms, "choose", 6),data};
            search->description = data ? tc_expression(terms, form, 2) : 0;
            if (!search->description) status = TC_DECIDED_NO_MEMORY;
        }
    }
    free(reading.blocks);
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

TcDecision tc_collection_try(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                             TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                             TcTerm *view, uint64_t *remaining) {
    if (search->advance && !advance(search)) return TC_DECIDED_DECLINED;
    TcDecision status = walk(terms, search, pattern, subject, false, program, opened, openings, view, NULL, remaining);
    search->advance = status != TC_DECIDED_INTERRUPTED;
    return status;
}

TcDecision tc_collection_next(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                              TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                              TcTerm *view, uint64_t *remaining) {
    do {
        TcDecision status = tc_collection_try(terms, search, pattern, subject, program, opened, openings, view, remaining);
        if (status != TC_DECIDED_DECLINED) return status;
    } while (search->length);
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
     * addressed by its port whether consumed or retained. An unknown
     * rest is no member, and no port leads into it. */
    if (kept == 1 || (size == 2 && !rest_term(terms, selected[1]))) { status = TC_DECIDED_DECLINED; goto done; }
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
        cut->part_names = part == selected[1] ? picked[1] :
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
                                  const TcCollectionLaw *law, TcCutSize size, bool witness, uint32_t spelling,
                                  TcCollectionCut *cut, uint64_t *remaining) {
    uint32_t arity = carrier_width(terms, subject, law->head);
    if (arity <= 1) return TC_DECIDED_DECLINED;
    uint32_t members = arity - 1;
    bool vector = law->kind == TC_VECTOR;
    if (!vector && (size.least > members || size.least > size.most)) return TC_DECIDED_DECLINED;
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
            uint32_t taken = 0;
            for (uint32_t i = 0; i < members; ++i) {
                bool full = taken >= size.most, needed = !full && size.least > taken && size.least - taken >= members - i;
                size_t action = 0, options = full ? 1 : (law->kind == TC_SET ? 3 : 2) - (size_t)needed;
                if (options > 1 && !choose(search, choices++, options, &action)) { free(actions); return TC_DECIDED_NO_MEMORY; }
                actions[i] = (uint8_t)(action + needed);
                taken += actions[i] != 0;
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
    uint32_t arity = carrier_width(terms, subject, law->head), fields = tc_arity(terms, selection);
    if (arity <= 1 || !fields) return TC_DECIDED_DECLINED;
    uint32_t members = arity - 1, start = 0, length = 0;
    TcTerm kind = tc_item(terms, selection, 0);
    uint8_t *actions = NULL;
    if (law->kind == TC_VECTOR) {
        if (fields != 3 || !tc_symbol_is(terms, kind, "segment") ||
            !cut_position(terms, tc_item(terms, selection, 1), members, &start) ||
            !cut_position(terms, tc_item(terms, selection, 2), members - start, &length)) return TC_DECIDED_DECLINED;
    } else {
        if (!tc_symbol_is(terms, kind, "cut") || fields > arity) return TC_DECIDED_DECLINED;
        actions = calloc(members, sizeof(*actions));
        if (!actions) return TC_DECIDED_NO_MEMORY;
        uint32_t next = 0;
        for (uint32_t i = 1; i < fields; ++i) {
            TcTerm port = tc_item(terms, selection, i);
            bool keep = tc_arity(terms, port) == 2 && tc_symbol_is(terms, tc_item(terms, port, 0), "keep");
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
    size_t total = tc_total_nodes(terms);
    uint8_t *plain = calloc(total, sizeof(*plain));
    if (!plain) return NULL;
    bool digits = plain_digits(terms, NULL);
    for (size_t i = 1; i < total; ++i) {
        const TcNode *node = tc_node_fast(terms, (TcTerm)i);
        if (node->kind == TC_RECYCLED_NODE || !node->ground || node->binding) continue;
        if (tc_is_number(terms, (TcTerm)i)) { plain[i] = digits; continue; }
        if (node->kind == TC_EXPRESSION && node->length) {
            TcChildren ch = tc_children(terms, (TcTerm)i);
            TcTerm head = tc_child(ch, 0);
            if (tc_binder_tag(terms, (TcTerm)i) != TC_SYNTAX || tc_free_name(terms, (TcTerm)i) ||
                tc_symbol_is(terms, head, "@bind") ||
                tc_builtin_collection_kind(terms, head) != TC_NOT_COLLECTION) continue;
            uint32_t j = 0;
            while (j < node->length && plain[tc_child(ch, j)]) ++j;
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

bool tc_collection_rest_term(const TcTerms *terms, TcTerm term) {
    return rest_term(terms, term);
}

bool tc_collection_firm_head(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    return firm(terms, program, head);
}

TcTerm tc_collection_pack(TcTerms *terms, const TcTerm *items, uint32_t count,
                          const TcCollectionLaw *law) {
    return pack(terms, items, count, law);
}

TcSpelling tc_collection_assembly_names(TcTerms *terms, const ProgramView *program,
                                        TcTerm from, TcSpelling style, TcTerm to) {
    TcTermMemo empty = {0};
    return assembly_names(terms, (Assembly){program, &empty}, from, style, to);
}

static bool open_made_terms(const TcTerms *terms, const TcCollectionLaw *law,
                            const TcTerm *made, uint32_t nm,
                            TcTerm **out, uint32_t *out_count, bool sort_result) {
    uint32_t total = 0;
    for (uint32_t i = 0; i < nm; ++i) {
        TcMemberSpan span = tc_member_span(terms, law, made[i]);
        if (span.count > UINT32_MAX - total) return false;
        total += span.count;
    }
    if (!total) {
        *out = NULL;
        *out_count = 0;
        return true;
    }
    TcTerm *buf = malloc((size_t)total * sizeof(*buf));
    if (!buf) return false;
    uint32_t k = 0;
    for (uint32_t i = 0; i < nm; ++i) {
        TcMemberSpan span = tc_member_span(terms, law, made[i]);
        if (span.splice) {
            for (uint32_t j = 0; j < span.count; ++j)
                buf[k++] = tc_item(terms, made[i], j + 1);
        } else if (span.count) {
            buf[k++] = made[i];
        }
    }
    if (sort_result && k > 1 && !tc_sort_terms(terms, buf, k)) {
        free(buf);
        return false;
    }
    *out = buf;
    *out_count = k;
    return true;
}

TcTerm tc_collection_apply_vec_splice(TcTerms *terms, TcTerm parent, const TcCollectionLaw *law,
                                      uint32_t index, uint32_t len,
                                      const TcTerm *repl, uint32_t nr) {
    if (!terms || !law) return 0;
    uint32_t pw = carrier_width(terms, parent, law->head);
    bool parent_is_carrier = pw != 0;
    uint32_t np = parent_is_carrier ? pw - 1 :
                  (law->unit && parent == law->unit) ? 0 :
                  (law->flatten ? 1 : 0);
    if (index > np || len > np - index) return 0;
    uint32_t nr_open = 0;
    for (uint32_t i = 0; i < nr; ++i) {
        TcMemberSpan span = tc_member_span(terms, law, repl[i]);
        if (span.count > UINT32_MAX - nr_open) return 0;
        nr_open += span.count;
    }
    uint32_t tail = np - (index + len);
    if (index > UINT32_MAX - 1 || nr_open > UINT32_MAX - 1 - index ||
        tail > UINT32_MAX - 1 - index - nr_open)
        return 0;
    uint32_t out_n = 1 + index + nr_open + tail;
    TcTerm local[32];
    TcTerm *items = out_n <= 32 ? local : malloc((size_t)out_n * sizeof(*items));
    if (!items) return 0;
    items[0] = law->head;
    uint32_t pos = 1;
    for (uint32_t i = 0; i < index; ++i)
        items[pos++] = parent_is_carrier ? tc_item(terms, parent, 1 + i) : parent;
    for (uint32_t i = 0; i < nr; ++i) {
        TcMemberSpan span = tc_member_span(terms, law, repl[i]);
        if (span.splice) {
            for (uint32_t j = 0; j < span.count; ++j)
                items[pos++] = tc_item(terms, repl[i], j + 1);
        } else if (span.count) {
            items[pos++] = repl[i];
        }
    }
    for (uint32_t i = index + len; i < np; ++i)
        items[pos++] = parent_is_carrier ? tc_item(terms, parent, 1 + i) : parent;
    TcTerm result = pack(terms, items, pos, law);
    if (items != local) free(items);
    return result;
}

TcTerm tc_collection_apply_delta(TcTerms *terms, TcTerm parent, const TcCollectionLaw *law,
                                 const TcTerm *taken, uint32_t nt,
                                 const TcTerm *made, uint32_t nm) {
    if (!terms || !law || law->kind == TC_VECTOR) return 0;
    uint32_t pw = carrier_width(terms, parent, law->head);
    bool parent_is_carrier = pw != 0;
    uint32_t np = parent_is_carrier ? pw - 1 :
                  (law->unit && parent == law->unit) ? 0 :
                  (law->flatten ? 1 : 0);
    bool needs_open = false;
    for (uint32_t i = 0; i < nm; ++i) {
        if ((law->unit && made[i] == law->unit) ||
            (law->flatten && carrier_width(terms, made[i], law->head) != 0)) {
            needs_open = true;
            break;
        }
    }
    TcTerm *opened = NULL;
    const TcTerm *m_src = made;
    uint32_t m_len = nm;
    if (needs_open) {
        if (!open_made_terms(terms, law, made, nm, &opened, &m_len, true)) return 0;
        m_src = opened;
    }
    if (np > UINT32_MAX - 1 || m_len > UINT32_MAX - 1 - np) {
        free(opened);
        return 0;
    }
    uint32_t cap = 1 + np + m_len;
    TcTerm local[32];
    TcTerm *out = cap <= 32 ? local : malloc((size_t)cap * sizeof(*out));
    if (!out) {
        free(opened);
        return 0;
    }
    out[0] = law->head;
    uint32_t out_n = 1;
    uint32_t ip = 0, it = 0, im = 0;
    for (;;) {
        while (ip < np) {
            TcTerm p = parent_is_carrier ? tc_item(terms, parent, 1 + ip) : parent;
            if (law->kind == TC_BAG) {
                if (it < nt) {
                    int tc = tc_term_order(terms, taken[it], p);
                    if (tc < 0) {
                        /* Strict multiplicity containment: taken[it] is absent or excess. */
                        if (out != local) free(out);
                        free(opened);
                        return 0;
                    }
                    if (tc == 0) {
                        ++ip;
                        ++it;
                        continue;
                    }
                }
                break;
            }
            while (it < nt && tc_term_order(terms, taken[it], p) < 0) ++it;
            if (it < nt && taken[it] == p) {
                ++ip;
                while (it < nt && taken[it] == p) ++it;
                continue;
            }
            break;
        }
        TcTerm pick = 0;
        if (ip < np && im < m_len) {
            TcTerm p = parent_is_carrier ? tc_item(terms, parent, 1 + ip) : parent;
            TcTerm m = m_src[im];
            if (tc_term_order(terms, p, m) <= 0) {
                pick = p;
                ++ip;
            } else {
                pick = m;
                ++im;
            }
        } else if (ip < np) {
            pick = parent_is_carrier ? tc_item(terms, parent, 1 + ip) : parent;
            ++ip;
        } else if (im < m_len) {
            pick = m_src[im++];
        } else {
            break;
        }
        if (law->kind != TC_SET || out_n == 1 || out[out_n - 1] != pick)
            out[out_n++] = pick;
    }
    if (law->kind == TC_BAG && it < nt) {
        /* Strict multiplicity containment: trailing taken[it..nt-1] absent or excess. */
        if (out != local) free(out);
        free(opened);
        return 0;
    }
    TcTerm result = pack(terms, out, out_n, law);
    if (out != local) free(out);
    free(opened);
    return result;
}
