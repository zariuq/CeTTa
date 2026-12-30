#include "equation_presentation.h"

#include "match.h"
#include "parser.h"
#include "space_alias.h"
#include "symbol.h"

Atom *cetta_presentation_parse_one(Arena *owner, const char *source) {
    size_t position = 0u;
    Atom *term = owner && source
        ? parse_sexpr(owner, source, &position)
        : NULL;
    return term && parser_rest_is_delimiters(source, &position)
        ? term
        : NULL;
}

bool cetta_patterns_overlap(Atom *left, Atom *right) {
    if (!left || !right) return false;
    /* Only the verdict is kept; the unifier and its syntax are dropped. */
    Arena scratch;
    arena_init(&scratch);
    Bindings overlap;
    bindings_init(&overlap);
    bool result = match_atoms(left, right, &overlap, &scratch);
    bindings_free(&overlap);
    arena_free(&scratch);
    return result;
}

/* One place in some patterns, with the part that each row has there, NULL
 * where it shows none. */
typedef struct PatternPlace {
    struct PatternPlace *next;
    Atom *part[];
} PatternPlace;

/* Patterns that nothing has told apart yet: each of the first LEFT rows from
 * each of the others. The places are still to be looked at. */
typedef struct {
    size_t len, left;
    uint32_t *row;
    PatternPlace *places;
} PatternGroup;

typedef struct {
    uint64_t key;
    size_t at;
} PatternShown;

typedef struct {
    const CettaPatternPairs *pairs;
    Arena arena;
} PatternWork;

/* What a part shows, as a number: nothing, some list, a list of a length, or
 * an atom. Two parts can meet one term only if they show the same, one of
 * them shows nothing, or one shows some list and the other a list. */
#define PATTERN_LIST UINT64_C(1)
#define PATTERN_LENGTH (UINT64_C(1) << 62u)
#define PATTERN_ATOM (UINT64_C(1) << 63u)

static uint64_t pattern_key(const PatternWork *work, Atom *part) {
    if (!part || part->kind == ATOM_VAR)
        return 0u;
    CettaPatternShows shows =
        work->pairs->shows(work->pairs->context, part);
    if (shows != CETTA_PATTERN_SHOWS_ITSELF)
        return shows == CETTA_PATTERN_SHOWS_A_LIST ? PATTERN_LIST : 0u;
    if (part->kind == ATOM_EXPR)
        return part->expr.len ? PATTERN_LENGTH | part->expr.len : PATTERN_ATOM;
    return PATTERN_ATOM | (UINT64_C(1) + atom_lane_hash(part));
}

static int pattern_shown_compare(const void *left, const void *right) {
    uint64_t a = ((const PatternShown *)left)->key;
    uint64_t b = ((const PatternShown *)right)->key;
    return (a > b) - (a < b);
}

/* How many of the sorted rows show less than KEY. */
static size_t pattern_below(const PatternShown *shown, size_t len, uint64_t key) {
    size_t low = 0u;
    while (low < len) {
        size_t middle = low + (len - low) / 2u;
        if (shown[middle].key < key)
            low = middle + 1u;
        else
            len = middle;
    }
    return low;
}

static PatternPlace *pattern_place(PatternWork *work, size_t len, PatternPlace **at) {
    PatternPlace *place = arena_alloc(
        &work->arena, sizeof(*place) + sizeof(*place->part) * len);
    if (place) {
        place->next = *at;
        *at = place;
    }
    return place;
}

/* A place for each of the first COUNT parts of WHOLE. */
static bool pattern_parts(PatternWork *work, size_t len, Atom *const *whole,
                          uint64_t count, PatternPlace **at) {
    for (uint64_t i = 0u; i < count; i++) {
        PatternPlace *place = pattern_place(work, len, at);
        if (!place)
            return false;
        for (size_t r = 0u; r < len; r++)
            place->part[r] = whole[r] ? whole[r]->expr.elems[i] : NULL;
    }
    return true;
}

static bool pattern_group_meets(PatternWork *work, PatternGroup group);

/* The rows A of GROUP with the rows B: the place DONE has given what it can,
 * but for its first PARTS parts. */
static bool pattern_rows_meet(PatternWork *work, const PatternGroup *group,
        const PatternPlace *done, const PatternShown *a, size_t a_len,
        const PatternShown *b, size_t b_len, uint64_t parts) {
    if (!a_len || !b_len ||
        (a_len == 1u && b_len == 1u && group->row[a->at] >= group->row[b->at]))
        return false;
    ArenaMark mark = arena_mark(&work->arena);
    PatternGroup some = {.len = a_len + b_len, .left = a_len};
    some.row = arena_alloc(&work->arena, sizeof(*some.row) * some.len);
    bool meets = !some.row;
    for (const PatternPlace *from = group->places; !meets && from; from = from->next) {
        PatternPlace *place = pattern_place(work, some.len, &some.places);
        meets = !place;
        for (size_t r = 0u; place && r < some.len; r++) {
            size_t at = r < a_len ? a[r].at : b[r - a_len].at;
            some.row[r] = group->row[at];
            place->part[r] = from->part[at];
        }
        if (place && from == done) {
            some.places = place->next;
            meets = !pattern_parts(work, some.len, place->part, parts, &some.places);
        }
    }
    meets = meets || pattern_group_meets(work, some);
    arena_reset(&work->arena, mark);
    return meets;
}

static bool pattern_group_meets(PatternWork *work, PatternGroup group) {
    enum { FEW = 4u };
    const size_t left = group.left, right = group.len - left;
    /* Look for a place that tells patterns apart, best one that all show. */
    PatternPlace *best = NULL;
    size_t hidden_at_best = SIZE_MAX;
    for (PatternPlace **at = &group.places;
         *at && hidden_at_best && right > FEW / left;) {
        PatternPlace *place = *at;
        size_t hidden = 0u;
        uint64_t shown = 0u;
        bool differ = false;
        for (size_t r = 0u; r < group.len; r++) {
            uint64_t key = pattern_key(work, place->part[r]);
            if (!key) {
                place->part[r] = NULL;
                hidden++;
                continue;
            }
            differ |= shown && key != shown;
            shown = key;
        }
        if (!differ) {
            /* It tells none apart: its parts may. */
            *at = place->next;
            if (!pattern_parts(work, group.len, place->part,
                    shown & PATTERN_LENGTH ? shown ^ PATTERN_LENGTH : 0u, at))
                return true;
            continue;
        }
        if (hidden < hidden_at_best) {
            best = place;
            hidden_at_best = hidden;
        }
        at = &place->next;
    }
    if (!best) {
        for (size_t i = 0u; i < left; i++)
            for (size_t j = left; j < group.len; j++)
                if (group.row[i] < group.row[j] && work->pairs->meet(
                        work->pairs->context, group.row[i], group.row[j]))
                    return true;
        return false;
    }
    PatternShown *a = arena_alloc(&work->arena, sizeof(*a) * group.len);
    if (!a)
        return true;
    for (size_t r = 0u; r < group.len; r++)
        a[r] = (PatternShown){pattern_key(work, best->part[r]), r};
    const PatternShown *b = a + left;
    qsort(a, left, sizeof(*a), pattern_shown_compare);
    qsort(a + left, right, sizeof(*a), pattern_shown_compare);
    /* First come the rows that show nothing, then some list, then lists. */
    size_t a_some = pattern_below(a, left, PATTERN_LIST), b_some = pattern_below(b, right, PATTERN_LIST);
    size_t a_lists = pattern_below(a, left, PATTERN_LENGTH), b_lists = pattern_below(b, right, PATTERN_LENGTH);
    size_t a_atoms = pattern_below(a, left, PATTERN_ATOM), b_atoms = pattern_below(b, right, PATTERN_ATOM);
    if (pattern_rows_meet(work, &group, best, a, a_lists, b, b_lists, 0u) ||
        pattern_rows_meet(work, &group, best, a, a_some, b + b_lists, right - b_lists, 0u) ||
        pattern_rows_meet(work, &group, best, a + a_lists, left - a_lists, b, b_some, 0u) ||
        pattern_rows_meet(work, &group, best, a + a_some, a_lists - a_some, b + b_lists, b_atoms - b_lists, 0u) ||
        pattern_rows_meet(work, &group, best, a + a_lists, a_atoms - a_lists, b + b_some, b_lists - b_some, 0u))
        return true;
    /* Rows that show the same go on together. */
    for (size_t i = a_lists, j = b_lists; i < left && j < right;) {
        uint64_t key = a[i].key;
        size_t i_end = i + pattern_below(a + i, left - i, key + 1u);
        j += pattern_below(b + j, right - j, key);
        size_t j_end = j + pattern_below(b + j, right - j, key + 1u);
        if (pattern_rows_meet(work, &group, best, a + i, i_end - i, b + j, j_end - j,
                key & PATTERN_LENGTH ? key ^ PATTERN_LENGTH : 0u))
            return true;
        i = i_end;
        j = j_end;
    }
    return false;
}

bool cetta_some_patterns_meet(Atom *const *patterns, uint32_t count,
                              const CettaPatternPairs *pairs) {
    if (!count)
        return false;
    PatternWork work = {.pairs = pairs};
    arena_init(&work.arena);
    /* Each pattern stands on both sides; a pair counts in one order. */
    PatternGroup group = {.len = (size_t)count * 2u, .left = count};
    group.row = arena_alloc(&work.arena, sizeof(*group.row) * group.len);
    PatternPlace *whole = pattern_place(&work, group.len, &group.places);
    bool meets = !group.row || !whole;
    for (size_t r = 0u; !meets && r < group.len; r++) {
        group.row[r] = (uint32_t)(r % count);
        whole->part[r] = patterns[r % count];
    }
    meets = meets || pattern_group_meets(&work, group);
    arena_free(&work.arena);
    return meets;
}

static bool presentation_init_cursor(
    Space *space, SymbolId head, SpaceEquationCursor *cursor) {
    if (space && head != SYMBOL_ID_NONE &&
        !(space_may_have_equational_aliases(space) &&
          space_alias_head_in_carrier_slow(space, head))) {
        return space_rule_cursor_init(
            space, head, CETTA_RULE_SYNTAX_FORMS, cursor);
    }
    *cursor = (SpaceEquationCursor){0};
    return false;
}

bool cetta_presentation_open_cursor(
    Space *space, SymbolId head, SpaceEquationCursor *cursor) {
    return cursor && presentation_init_cursor(space, head, cursor);
}

bool cetta_equation_presentation_exact_atoms(
    Arena *scratch, Space *space, SymbolId head,
    Atom *const *expected, size_t expected_count) {
    if (!scratch || !space || !expected || expected_count == 0u ||
        head == SYMBOL_ID_NONE) {
        return false;
    }
    SpaceEquationCursor cursor;
    if (!cetta_presentation_open_cursor(space, head, &cursor))
        return false;
    Atom **expected_lhs = arena_alloc(
        scratch, expected_count * sizeof(*expected_lhs));
    if (!expected_lhs) return false;
    for (size_t index = 0u; index < expected_count; index++) {
        expected_lhs[index] = expected[index] &&
                expected[index]->kind == ATOM_EXPR &&
                expected[index]->expr.len == 3u &&
                atom_is_symbol(expected[index]->expr.elems[0], "=")
            ? expected[index]->expr.elems[1]
            : NULL;
        if (!expected_lhs[index]) return false;
    }

    size_t matched = 0u;
    for (;;) {
        SpaceEquationOccurrenceId occurrence_id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &occurrence_id);
        if (step == SPACE_EQUATION_CURSOR_END) break;
        if (step != SPACE_EQUATION_CURSOR_ITEM) return false;
        SpaceEquationOccurrence occurrence;
        if (!space_rule_occurrence_resolve(occurrence_id, CETTA_RULE_SYNTAX_FORMS, &occurrence)) {
            return false;
        }
        if (matched < expected_count &&
            atom_alpha_eq(occurrence.equation, expected[matched])) {
            matched++;
            continue;
        }

        /* The Space cursor intentionally includes wildcard-head equations:
         * they might match this operation.  An equation whose structured
         * head is provably disjoint is merely a consumer of the operation,
         * not another definition of it.  Any overlapping wildcard still
         * invalidates the exact admitted presentation. */
        for (size_t index = 0u; index < expected_count; index++) {
            if (cetta_patterns_overlap(
                    occurrence.lhs, expected_lhs[index])) {
                return false;
            }
        }
    }
    return matched == expected_count;
}

bool cetta_equation_presentation_exact(
    Arena *scratch, Space *space, const char *head_name,
    const char *const *expected_sources, size_t expected_count) {
    if (!scratch || !space || !head_name || !expected_sources ||
        expected_count == 0u || !g_symbols) {
        return false;
    }
    SymbolId head = symbol_intern_cstr(g_symbols, head_name);
    Atom **expected = arena_alloc(
        scratch, expected_count * sizeof(*expected));
    if (!expected) return false;
    for (size_t index = 0u; index < expected_count; index++) {
        expected[index] = cetta_presentation_parse_one(
            scratch, expected_sources[index]);
        if (!expected[index]) return false;
    }
    return cetta_equation_presentation_exact_atoms(
        scratch, space, head, expected, expected_count);
}
