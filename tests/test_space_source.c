#include <assert.h>
#include <stdio.h>
#include "space_source.h"
#include "native_query.h"
#include "relational_cursor.h"
#include "space_match_backend.h"
#include "space_file.h"

static Atom *fact(Arena *a, const char *x) {
    return atom_expr2(a, atom_symbol(a, "edge"), atom_symbol(a, x));
}

static uint64_t pull(SpaceOccurrenceCursor *reader, CettaIndex expected, Atom *term) {
    CettaIndex row;
    AtomId id;
    assert(space_occurrence_cursor_next_id(reader, &row, &id) == SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(row == expected);
    assert(id != CETTA_ATOM_ID_NONE);
    assert(atom_eq(term_universe_get_atom(space_occurrence_cursor_universe(reader), id), term));
    assert(atom_eq(space_occurrence_cursor_atom(reader, row), term));
    uint64_t number = space_occurrence_cursor_number(reader);
    assert(number);
    return number;
}

static void ended(SpaceOccurrenceCursor *reader) {
    CettaIndex row;
    Atom *term;
    assert(space_occurrence_cursor_next(reader, &row, &term) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(reader);
}

static CettaGsltTermViewStatusV1 resolve_last(void *ctx, Atom *source, Atom **out) {
    Atom **pair = ctx;
    *out = source == pair[1] ? pair[0] : source;
    return CETTA_GSLT_TERM_VIEW_OK_V1;
}

static bool forbid_numbers(void *ctx, const AtomId *ids, uint64_t weight) {
    (void)ids;
    (void)weight;
    *(bool *)ctx = true;
    return false;
}

static CettaRelationalPlan *joined(Space *s, Arena *a, Atom *left, Atom *right,
                                   uint64_t expected, size_t width) {
    CettaCount was = space_source_materialized(s->overlay_base->source);
    Atom *legs[] = {left,right};
    uint64_t count = 0;
    assert(space_match_count_conjunction64(s, a, legs, 2, NULL, &count));
    assert(count == expected);
    CettaRelationalPlan *plan = NULL;
    assert(!cetta_relational_plan_prepare(s, a, legs, 2, NULL,
        CETTA_RELATIONAL_ADMIT_ENUMERATION, &plan) && !plan);
    assert(cetta_relational_plan_prepare(s, a, legs, 2, NULL,
        CETTA_RELATIONAL_ADMIT_FULL_QUERY, &plan));
    const CettaRelationalPlanInfo *info = cetta_relational_plan_info(plan);
    assert(info->encoding == CETTA_RELATIONAL_PROJECTED_SYMBOL_KEYS);
    assert(info->variable_count == width);
    assert(cetta_relational_plan_count(plan, s, &count, NULL) && count == expected);
    bool leaked = false;
    assert(!cetta_relational_plan_enumerate(plan, s, forbid_numbers, &leaked, &count, NULL));
    assert(!leaked);
    assert(!cetta_relational_plan_ground_rows(plan));
    assert(!cetta_relational_plan_probe(plan, s, 2, forbid_numbers, &leaked, &count, NULL));
    assert(!leaked && count == expected);
    for (uint64_t cap = 1u; cap < 4u; ++cap) {
        uint64_t observed = UINT64_MAX;
        assert(cetta_relational_plan_probe(plan, s, cap, NULL, NULL, &observed, NULL));
        assert(observed == (expected < cap ? expected : cap));
        CettaNativeQueryProbe reply = {77, left};
        assert(cetta_native_query_probe(s, a, legs, 2, cap, NULL, &reply) == CETTA_NATIVE_QUERY_DONE);
        assert(reply.observed == observed && !reply.only);
        assert(cetta_native_query_probe(s, a, legs, 2, 2, left, &reply) == CETTA_NATIVE_QUERY_DECLINED);
        assert(reply.observed == observed && !reply.only);
    }
    CettaRelationalCountCursor *cursor = NULL;
    assert(cetta_relational_count_cursor_open(plan, s, &cursor));
    uint64_t spent;
    CettaRelationalCountStatus status;
    do {
        status = cetta_relational_count_cursor_advance(cursor, s, 1, &spent);
        assert(spent <= 1);
    } while (status == CETTA_RELATIONAL_COUNT_PAUSED);
    assert(status == CETTA_RELATIONAL_COUNT_COMPLETE);
    assert(cetta_relational_count_cursor_result(cursor, s, &count, NULL) && count == expected);
    cetta_relational_count_cursor_free(cursor);
    assert(space_source_materialized(s->overlay_base->source) == was);
    return plan;
}

static void repeated(TermUniverse *u, Arena *a, const char *path, uint64_t copies) {
    Space base, view;
    space_init_with_universe(&base, u);
    space_init_with_universe(&view, u);
    const char *why;
    assert(space_open_file_overlay(&view, &base, path, &why));
    Atom *h = atom_symbol(a, "m");
    Atom *x = atom_var(a, "x"), *y = atom_var(a, "y");
    Atom *z = atom_var_with_id(a, "x", var_id_from_base(90001));
    assert(!var_id_eq(x->var_id,z->var_id));
    Atom *v = atom_var_with_id(a, "different-spelling", x->var_id);
    Atom *same = atom_expr(a, (Atom *[]){h,x,y,y,v}, 5);
    Atom *apart = atom_expr(a, (Atom *[]){h,x,y,y,z}, 5);
    Atom *av = atom_symbol(a, "a"), *bv = atom_symbol(a, "b");
    Atom *first = atom_expr(a, (Atom *[]){h,av,bv,bv,av}, 5);
    Atom *ends = atom_expr(a, (Atom *[]){h,av,y,y,av}, 5);
    uint64_t count, examined;
    assert(space_match_count_flat_linear64(&view, a, same, &count, &examined));
    assert(count == 1 + copies && examined >= count);
    assert(space_match_count_flat_linear64(&view, a, apart, &count, &examined));
    assert(count == 3 + copies);
    assert(space_match_count_flat_linear64(&view, a, ends, &count, &examined));
    assert(count == copies);
    Atom *pair[] = {x,z};
    CettaGsltTermViewV1 resolved = {.source = apart, .resolve = resolve_last, .resolve_context = pair};
    assert(!space_match_count_flat_linear_view64(&view, a, &resolved,
        CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_OBSERVED_V1, &count, &examined));
    assert(space_match_count_flat_linear_view64(&view, a, &resolved,
        CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_DEAD_V1, &count, &examined));
    assert(count == 1 + copies);
    assert(space_source_materialized(base.source) == 0);

    Atom *w = atom_var(a, "w");
    Atom *flip = atom_expr(a, (Atom *[]){h,y,x,x,y}, 5);
    Atom *one = atom_expr(a, (Atom *[]){h,x,z,z,x}, 5);
    Atom *none = atom_expr(a, (Atom *[]){h,w,z,z,w}, 5);
    CettaRelationalPlan *past = joined(&view,a,same,flip,2*copies,2);
    cetta_relational_plan_free(joined(&view,a,same,one,copies*copies+1,1));
    cetta_relational_plan_free(joined(&view,a,same,none,(1+copies)*(1+copies),0));
    SpaceSourceRead *scan = space_source_read(&view, same);
    CettaIndex pos = 0, next = 0;
    assert(scan && space_source_next(scan, &pos) == SPACE_OCCURRENCE_CURSOR_ITEM);
    uint64_t ticket = space_source_ticket(scan);
    assert(ticket && atom_eq(first, term_universe_get_atom(u, space_source_current(scan))));
    SpaceSourceRead *clone = space_source_clone(scan, false);
    assert(clone && space_remove(&view, first));
    assert(!cetta_relational_plan_valid_for(past, &view));
    assert(!cetta_relational_plan_count(past, &view, &count, NULL));
    cetta_relational_plan_free(past);
    past = joined(&view,a,same,flip,2*(copies-1),2);
    assert(space_match_count_flat_linear64(&view, a, same, &count, &examined));
    assert(count == copies);
    for (uint64_t i = 0; i < copies; ++i) {
        assert(space_source_next(scan, &next) == SPACE_OCCURRENCE_CURSOR_ITEM && pos < next);
        assert(space_source_next(clone, &pos) == SPACE_OCCURRENCE_CURSOR_ITEM && pos == next);
        assert(space_source_ticket(scan) == space_source_ticket(clone));
        assert(space_source_ticket(scan) != ticket);
    }
    assert(space_source_next(scan, &pos) == SPACE_OCCURRENCE_CURSOR_END);
    assert(space_source_next(clone, &pos) == SPACE_OCCURRENCE_CURSOR_END);
    space_source_release(clone);
    space_source_release(scan);
    /* Both walks lend exactly the satisfying rows across a removal. */
    assert(space_source_materialized(base.source) == 1 + copies);
    /* Local additions share the plan. A mixed numeric pair has to go
     * back to dialect equality even when its two records compare alike. */
    Atom *second = atom_expr(a, (Atom *[]){h,bv,av,av,bv}, 5);
    Atom *different = atom_expr(a, (Atom *[]){h,bv,av,av,av}, 5);
    space_add(&view, second);
    space_add(&view, different);
    assert(!cetta_relational_plan_valid_for(past, &view));
    cetta_relational_plan_free(past);
    cetta_relational_plan_free(joined(&view,a,same,flip,4*(copies-1),2));
    cetta_relational_plan_free(joined(&view,a,same,one,(copies-1)*(copies-1)+4,1));
    assert(space_match_count_flat_linear64(&view, a, same, &count, &examined));
    assert(count == copies + 1);
    assert(space_match_count_flat_linear_view64(&view, a, &resolved,
        CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_DEAD_V1, &count, &examined));
    assert(count == copies + 1);
    assert(space_source_materialized(base.source) == 1 + copies);
    Space resident;
    space_init_with_universe(&resident, u);
    for (unsigned i = 0; i < 128; ++i) {
        space_add(&resident, second);
        space_add(&resident, different);
        space_add(&resident, first);
    }
    for (unsigned i = 0; i < 3; ++i) {
        if (i == 1) space_match_native_ensure_trie(&resident);
        assert(space_match_count_flat_linear64(&resident, a, same, &count, &examined));
        assert(count == 256);
        assert(space_match_count_flat_linear_view64(&resident, a, &resolved,
            CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_DEAD_V1, &count, &examined));
        assert(count == 256);
        assert(space_match_count_flat_linear64(&resident, a, apart, &count, &examined));
        assert(count == 384);
    }
    /* A resolved coordinate can be much larger than the source.
     * An explicit pattern and a borrowed view must make the same cut. */
    Atom *deep = h;
    for (unsigned i = 0; i < 12; ++i) deep = atom_expr2(a, deep, deep);
    Atom *wide = atom_expr(a, (Atom *[]){h,x,y,y,deep}, 5);
    assert(!space_match_count_flat_linear64(&resident, a, wide, &count, &examined));
    pair[0] = deep;
    assert(!space_match_count_flat_linear_view64(&resident, a, &resolved,
        CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_DEAD_V1, &count, &examined));
    assert(!count && !examined);
    Atom *mixed = atom_expr(a, (Atom *[]){h,bv,atom_int(a,1),atom_float(a,1.0),bv}, 5);
    space_add(&view, mixed);
    CettaRelationalPlan *unsupported = NULL;
    assert(!cetta_relational_plan_prepare(&view, a, (Atom *[]){same,flip}, 2, NULL,
        CETTA_RELATIONAL_ADMIT_FULL_QUERY, &unsupported) && !unsupported);
    space_add(&resident, mixed);
    assert(!space_match_count_flat_linear64(&view, a, same, &count, &examined));
    assert(!space_match_count_flat_linear64(&resident, a, same, &count, &examined));
    space_free(&resident);
    space_free(&view);
    space_free(&base);
}

int main(int argc, char **argv) {
    assert(argc == 4);
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;

    Arena persistent, scratch;
    arena_init(&persistent);
    arena_init(&scratch);
    TermUniverse u;
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &persistent);
    Space base, view;
    space_init_with_universe(&base, &u);
    space_init_with_universe(&view, &u);
    const char *why;
    view.kind = SPACE_KIND_SET;
    assert(!space_open_file_overlay(&view, &base, argv[1], &why) && why);
    assert(!space_length64(&base) && !space_length64(&view));
    view.kind = SPACE_KIND_ATOM;
    assert(space_open_file_overlay(&view, &base, argv[1], &why));
    CettaCount size = space_length64(&base);
    assert(size > 4096 && size == space_length64(&view));
    assert(space_source_materialized(base.source) == 0);

    SpaceOccurrenceCursor a, before, boundary, live;
    Atom *x = fact(&scratch, "x"), *y = fact(&scratch, "y");
    Atom *end = fact(&scratch, "tail");
    Atom *many = atom_expr2(&scratch, atom_symbol(&scratch, "edge"), atom_var(&scratch, "k"));
    assert(space_occurrence_cursor_init(&view, fact(&scratch, "missing"), &a));
    ended(&a);
    uint64_t count, examined;
    assert(space_match_count_flat_linear64(&view, &scratch, many, &count, &examined));
    assert(count == 3 && !examined);
    assert(space_match_count_flat_linear64(&view, &scratch, x, &count, &examined));
    assert(count == 2 && !examined);
    assert(space_source_materialized(base.source) == 0);
    assert(space_occurrence_cursor_init(&view, x, &a));
    assert(space_occurrence_cursor_offer(&a) == 2);
    uint64_t first = pull(&a, size-3, x);
    uint64_t second = pull(&a, size-1, x);
    assert(first != second);
    ended(&a);
    assert(space_source_materialized(base.source) == 2);
    space_add(&view, end);
    assert(space_length64(&view) == size+1);
    assert(space_occurrence_cursor_init(&view, many, &a));
    assert(space_occurrence_cursor_clone_unstarted(&a, &before));
    assert(pull(&a, size-3, x) == first);
    assert(space_remove(&view, x));
    assert(!space_read_token_matches_live_space(a.read, &view));
    assert(space_match_count_flat_linear64(&view, &scratch, many, &count, &examined));
    assert(count == 3);
    assert(space_match_count_flat_linear64(&view, &scratch, x, &count, &examined));
    assert(count == 1);
    uint64_t middle = pull(&a, size-2, y);
    assert(pull(&a, size-1, x) == second);
    assert(space_occurrence_cursor_clone(&a, &boundary));
    assert(space_occurrence_cursor_init_in_slot_order(&view, many, &live));
    assert(pull(&live, size-3, y) == middle);
    assert(pull(&live, size-2, x) == second);
    uint64_t tail = pull(&live, size-1, end);
    ended(&live);
    assert(first != tail && second != tail && middle != tail);
    assert(space_remove(&view, x));
    assert(space_remove(&view, end));
    space_add(&view, x);
    assert(space_occurrence_cursor_init(&view, many, &live));
    assert(pull(&live, size-3, y) == middle);
    uint64_t added = pull(&live, size-2, x);
    assert(added != first && added != middle && added != second && added != tail);
    ended(&live);
    /* Match, removal and re-add never interned the other records. */
    assert(space_source_materialized(base.source) == 3);
    space_free(&view);
    space_free(&base);
    TermUniverseCollectionReport report = {0};
    assert(term_universe_collect(&u, &report));
    assert(pull(&before, size-3, x) == first);
    assert(pull(&before, size-2, y) == middle);
    assert(pull(&before, size-1, x) == second);
    assert(pull(&before, size, end) == tail);
    ended(&before);
    assert(pull(&boundary, size, end) == tail);
    ended(&boundary);
    assert(pull(&a, size, end) == tail);
    ended(&a);
    repeated(&u, &scratch, argv[2], 2);
    repeated(&u, &scratch, argv[3], 1);
    term_universe_free(&u);
    arena_free(&scratch);
    arena_free(&persistent);
    symbol_table_free(&symbols);
    puts("PASS: file-backed cuts retain selected copies across erase, append, clone, teardown and collection");
    return 0;
}
