#include "petta_semantics.h"
#include "term_graph.h"
#include "term_canon.h"
#include "stats.h"
#include "tests/test_runtime_stats_stubs.h"

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* An independently recursive tree walk for small generated cases. Leaf
 * order is exercised separately below; this reference has no pair memo. */
static int tree_order(const Atom *left, const Atom *right) {
    if (left->kind == ATOM_EXPR && right->kind == ATOM_EXPR &&
        left->expr.len && right->expr.len) {
        CettaExprLen n = left->expr.len < right->expr.len
            ? left->expr.len : right->expr.len;
        for (CettaExprIndex i = 0u; i < n; i++) {
            int order = tree_order(left->expr.elems[i], right->expr.elems[i]);
            if (order)
                return order;
        }
        return left->expr.len < right->expr.len ? -1 :
               left->expr.len > right->expr.len ? 1 : 0;
    }
    int order = 99;
    assert(petta_semantics_term_compare(left, right, &order));
    return order;
}

static void expect(const Atom *left, const Atom *right, int expected) {
    int forward = 99, backward = 99;
    assert(petta_semantics_term_compare(left, right, &forward));
    assert(petta_semantics_term_compare(right, left, &backward));
    assert(forward == expected && backward == -expected);
}

/* Graph headers use the same expression/leaf boundary as ordinary finite
 * terms. Nil precedes atoms (including the distinct symbol "[]"), while
 * nonempty expressions have compound class. */
static void expression_boundary_cases(Arena *arena) {
    const uint8_t embedded[] = {'[', ']', 0u, 'x'};
    Atom *leaves[] = {
        atom_var_with_id(arena, "x", var_id_from_base(7u)), atom_int(arena, -1),
        atom_float(arena, NAN), atom_string(arena, "[]"),
        atom_symbol(arena, "A"), atom_symbol(arena, "[]"),
        atom_symbol(arena, "z"), atom_bool(arena, false),
        atom_bool(arena, true),
        atom_symbol_id(arena, symbol_intern_bytes(g_symbols, embedded, sizeof(embedded))),
    };
    Atom *child = atom_int(arena, 7);
    Atom *expressions[] = {
        atom_expr(arena, NULL, 0u), atom_expr(arena, &child, 1u),
    };
    for (size_t e = 0; e < 2u; ++e) {
        for (size_t l = 0; l < sizeof(leaves) / sizeof(leaves[0]); ++l) {
            int ordinary = 99, boundary = 99;
            assert(petta_semantics_term_compare(expressions[e], leaves[l], &ordinary));
            assert(petta_semantics_term_compare_expression_boundary(e != 0u, leaves[l], &boundary));
            assert(boundary == ordinary);
            {
                assert((int)term_graph_value_compare(expressions[e], leaves[l]) == ordinary);
                assert((int)term_graph_value_compare(leaves[l], expressions[e]) == -ordinary);
            }
        }
    }
    int sentinel = 77;
    assert(!petta_semantics_term_compare_expression_boundary(false, NULL, &sentinel));
    assert(!petta_semantics_term_compare_expression_boundary(false, expressions[0], &sentinel));
    assert(sentinel == 77);
}

static uint32_t random_state = 1701u;
static uint32_t next_random(void) {
    random_state ^= random_state << 13u;
    random_state ^= random_state >> 17u;
    random_state ^= random_state << 5u;
    return random_state;
}

static void finite_cases(Arena *arena) {
    enum { COUNT = 256 };
    Atom *nodes[COUNT];
    for (unsigned i = 0u; i < COUNT; i++) {
        unsigned kind = next_random() % 5u;
        if (!i || kind < 2u)
            nodes[i] = atom_int(arena, (int)(next_random() % 17u) - 8);
        else if (kind == 2u)
            nodes[i] = atom_var_with_id(arena, "x", var_id_from_base(next_random() % 17u + 1u));
        else if (kind == 3u)
            nodes[i] = atom_expr2(arena, nodes[next_random() % i], nodes[next_random() % i]);
        else {
            Atom *child = nodes[next_random() % i];
            nodes[i] = atom_expr(arena, &child, 1u);
        }
    }
    for (unsigned i = 0u; i < 100000u; i++) {
        const Atom *a = nodes[next_random() % COUNT];
        const Atom *b = nodes[next_random() % COUNT];
        const Atom *c = nodes[next_random() % COUNT];
        int ab = 99, bc = 99, ac = 99;
        expect(a, b, tree_order(a, b));
        assert(petta_semantics_term_compare(a, b, &ab));
        assert(petta_semantics_term_compare(b, c, &bc));
        assert(petta_semantics_term_compare(a, c, &ac));
        if (ab <= 0 && bc <= 0)
            assert(ac <= 0);
        if (i < 1000u) {
            assert((int)term_graph_value_compare((Atom *)a, (Atom *)b) == ab);

        }
    }
    Atom *integer = atom_int(arena, 1);
    Atom *floating = atom_float(arena, 1.0);
    expect(floating, integer, -1);
    expect(atom_float(arena, -0.0), atom_float(arena, 0.0), -1);
    expect(atom_float(arena, NAN), atom_float(arena, NAN), 0);
    {
        /* Two NaNs of different payloads are two terms, ordered as SWI
         * orders them: by the payload's value, its sign included. */
        uint64_t quiet = UINT64_C(0x7ff8000000000000);
        uint64_t negative = UINT64_C(0xfff8000000000000);
        uint64_t larger = UINT64_C(0x7ff8000000000001);
        double q, n, l;
        memcpy(&q, &quiet, sizeof q);
        memcpy(&n, &negative, sizeof n);
        memcpy(&l, &larger, sizeof l);
        expect(atom_float(arena, n), atom_float(arena, q), -1);
        expect(atom_float(arena, q), atom_float(arena, l), -1);
        expect(atom_float(arena, l), atom_float(arena, -1.0e308), -1);
    }
    expect(atom_float(arena, -INFINITY), integer, -1);
    expect(atom_float(arena, INFINITY), integer, 1);
    expect(atom_int(arena, INT64_C(9007199254740993)),
           atom_float(arena, 9007199254740992.0), 1);
    Atom *x = atom_var_with_id(arena, "x", var_id_from_base(20u));
    Atom *same_x = atom_var_with_id(arena, "renamed", var_id_from_base(20u));
    Atom *other_x = atom_var_with_id(arena, "x", var_id_from_base(21u));
    expect(x, same_x, 0);
    expect(x, other_x, -1);
    expect(x, integer, -1);
    expect(integer, atom_string(arena, "a"), -1);
    expect(atom_string(arena, "z"), atom_symbol(arena, "a"), -1);
    const uint8_t text_a[] = {'a', 0u, 'b'}, text_b[] = {'a', 0u, 'c'};
    expect(atom_symbol_id(arena, symbol_intern_bytes(g_symbols, text_a, 3u)),
           atom_symbol_id(arena, symbol_intern_bytes(g_symbols, text_b, 3u)), -1);
    expect(atom_symbol(arena, "a"),
           atom_symbol_id(arena, symbol_intern_bytes(g_symbols, text_a, 3u)), -1);
    expect(atom_expr(arena, NULL, 0u), atom_symbol(arena, "a"), -1);
    expect(atom_expr(arena, NULL, 0u), atom_symbol(arena, "Zebra"), -1);
    expect(atom_expr(arena, NULL, 0u), atom_symbol(arena, "[]"), -1);
    Atom *duplicate = atom_int(arena, 1);
    Atom *sorted = petta_semantics_msort(arena,
        atom_expr3(arena, integer, floating, duplicate));
    assert(sorted && sorted->expr.len == 3u);
    assert(sorted->expr.elems[0] == floating);
    assert(sorted->expr.elems[1] == integer);
    assert(sorted->expr.elems[2] == duplicate);
}

static void shared_case(size_t depth) {
    Atom *a = calloc(depth + 1u, sizeof(*a));
    Atom *b = calloc(depth + 1u, sizeof(*b));
    Atom **edges_a = calloc(2u * (depth + 1u), sizeof(*edges_a));
    Atom **edges_b = calloc(2u * (depth + 1u), sizeof(*edges_b));
    assert(a && b && edges_a && edges_b);
    a[0].kind = b[0].kind = ATOM_GROUNDED;
    a[0].ground.gkind = b[0].ground.gkind = GV_INT;
    a[0].ground.ival = b[0].ground.ival = 7;
    for (size_t i = 1u; i <= depth; i++) {
        a[i].kind = b[i].kind = ATOM_EXPR;
        a[i].expr.len = b[i].expr.len = 2u;
        a[i].expr.elems = &edges_a[2u*i];
        b[i].expr.elems = &edges_b[2u*i];
        edges_a[2u*i] = edges_a[2u*i+1u] = &a[i-1u];
        edges_b[2u*i] = edges_b[2u*i+1u] = &b[i-1u];
    }
    test_runtime_stats_reset_counters();
    int order = 99;
    assert(petta_semantics_term_compare(&a[depth], &b[depth], &order) && order == 0);
    assert(test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_TERM_ORDER_PAIR_VISIT) <= 4u*depth+8u);
    assert(test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_TERM_ORDER_FRONTIER_PEAK) <= depth);
    test_runtime_stats_reset_counters();
    assert(term_graph_value_compare(&a[depth], &b[depth]) == CETTA_TERM_ORDER_EQUAL);
    assert(test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_TERM_ORDER_PRODUCT_PAIR) <= 4u*depth+1u);
    assert(test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_TERM_ORDER_PRODUCT_EDGE) <= 4u*depth);
    b[0].ground.ival = 8;
    expect(&a[depth], &b[depth], -1);
    free(edges_b);
    free(edges_a);
    free(b);
    free(a);
}

static void active_pair_is_not_equal(void) {
    Atom a = {.kind = ATOM_EXPR}, b = {.kind = ATOM_EXPR};
    Atom zero = {.kind = ATOM_GROUNDED}, one = {.kind = ATOM_GROUNDED};
    zero.ground.gkind = one.ground.gkind = GV_INT;
    one.ground.ival = 1;
    Atom *a_children[] = {&a, &zero};
    Atom *b_children[] = {&b, &one};
    a.expr.len = b.expr.len = 2u;
    a.expr.elems = a_children;
    b.expr.elems = b_children;
    int order = 99;
    assert(!petta_semantics_term_compare(&a, &b, &order));
    assert(!petta_semantics_term_compare(&b, &a, &order));
    expect(&a, &a, 0);
    assert(term_graph_value_compare(&a, &b) ==
           CETTA_TERM_ORDER_INCOMPARABLE);
}

static Atom *cyclic_value(Arena *arena, bool unrolled, int leaf) {
    CettaTermGraph *graph = term_graph_new();
    assert(graph);
    uint32_t root = term_graph_add_compound(graph, symbol_intern_cstr(g_symbols, "f"), 2u);
    uint32_t number = term_graph_add_leaf(graph, atom_int(arena, leaf));
    uint32_t inner = unrolled
        ? term_graph_add_compound(graph, symbol_intern_cstr(g_symbols, "f"), 2u) : root;
    assert(term_graph_set_child(graph, root, 0u, number));
    assert(term_graph_set_child(graph, root, 1u, inner));
    if (unrolled) {
        assert(term_graph_set_child(graph, inner, 0u, number));
        assert(term_graph_set_child(graph, inner, 1u, root));
    }
    assert(term_graph_seal(graph));
    Atom *value = term_graph_node_value(arena, graph, root, NULL);
    assert(value);
    term_graph_release(graph);
    return value;
}

static void uniqueness_hash_domains(Arena *arena) {
    CettaTermGraph *graph = term_graph_new();
    uint32_t nil = term_graph_add_nil(graph);
    assert(term_graph_seal(graph));
    Atom *view = term_graph_node_value(arena, graph, nil, NULL);
    Atom *plain = atom_expr(arena, NULL, 0u);
    assert(view && atom_eq(view, plain));
    uint64_t hash = UINT64_MAX;
    assert(!atom_spread_hash(view, &hash) && hash == UINT64_MAX);
    assert(atom_spread_hash(plain, &hash));
    Atom unknown = *plain;
    unknown.structural_facts = 0u;
    assert(!atom_spread_hash(&unknown, &hash));
    for (unsigned reverse = 0u; reverse < 2u; reverse++) {
        Atom *values[202];
        for (unsigned i = 0u; i < 100u; i++)
            values[i] = values[i + 102u] = atom_int(arena, i);
        values[100] = reverse ? plain : view;
        values[101] = reverse ? view : plain;
        Atom *source = atom_expr(arena, values, 202u);
        Atom *set = petta_semantics_list_to_set(arena, source);
        Atom *alpha = petta_semantics_alpha_unique(arena, source);
        assert(set && alpha && set->expr.len == 101u && alpha->expr.len == 101u);
        for (unsigned i = 0u; i < 100u; i++)
            assert(set->expr.elems[i]->ground.ival == i && alpha->expr.elems[i]->ground.ival == i);
        assert(set->expr.elems[100] == values[100]);
    }
    Atom *left = atom_expr2(arena, atom_symbol(arena, "Box"), view);
    Atom *right = atom_expr2(arena, atom_symbol(arena, "Box"), plain);
    assert(atom_eq(left, right));
    assert(petta_semantics_list_to_set(arena, atom_expr2(arena, left, right))->expr.len == 1u);
    Atom *cycle = cyclic_value(arena, false, 1);
    Atom *unrolled = cyclic_value(arena, true, 1);
    assert(atom_eq(cycle, unrolled));
    uint64_t cycle_hash, unrolled_hash;
    assert(atom_spread_hash(cycle, &cycle_hash) && atom_spread_hash(unrolled, &unrolled_hash));
    assert(cycle_hash == unrolled_hash);
    Atom *open_cycle = term_graph_open_value(arena, cycle);
    assert(atom_eq(cycle, open_cycle) && atom_spread_hash(open_cycle, &unrolled_hash));
    assert(cycle_hash == unrolled_hash);
    assert(petta_semantics_list_to_set(arena, atom_expr2(arena, cycle, unrolled))->expr.len == 1u);
    term_graph_release(graph);
}

static uint64_t one_occurrence(const Atom *node) {
    (void)node;
    return 1u;
}

static Atom *map_float(Arena *dst, Atom *leaf, void *count) {
    if (leaf->kind != ATOM_GROUNDED || leaf->ground.gkind != GV_FLOAT)
        return leaf;
    ++*(size_t *)count;
    return atom_float(dst, round(leaf->ground.fval));
}

/* The allocation order, the order in which inputs are read, and the
 * number of occurrences of a repeated answer are independent. */
static void occurrence_copy_case(void) {
    Arena source, copy;
    arena_init_detached(&source);
    arena_init_detached(&copy);
    Atom *a = atom_int(&source, 7), *b = atom_int(&source, 11);
    Atom *pair = atom_expr2(&source, a, b);
    Atom *twin = atom_expr2(&source, a, b);
    Atom *other = atom_expr2(&source, b, a);
    assert(pair != twin && atom_is_exact_data(pair));
    Atom *data = atom_expr3(&source, pair, twin, other);
    Atom *owned = atom_copy_value(&copy, data);
    assert(owned && atom_eq(data, owned));
    assert(owned->expr.elems[0] == owned->expr.elems[1]);
    assert(owned->expr.elems[0] != owned->expr.elems[2]);
    assert(owned->expr.elems[0] != pair && owned->expr.elems[0] != twin);
    assert(atom_occurrence_weight(data, one_occurrence) == 10u);
    assert(atom_occurrence_weight(owned, one_occurrence) == 10u);
    Atom *unknown = atom_var(&source, "$x");
    assert(!atom_is_exact_data(atom_expr2(&source, a, unknown)));
    assert(!atom_is_exact_data(atom_he_evaluated_copy(&source, pair)));
    Atom unmarked = *data;
    unmarked.structural_facts &= ~ATOM_STRUCTURAL_FACTS_VALID;
    assert(!atom_is_exact_data(&unmarked));
    Atom *number = atom_float(&source, 1.25);
    Atom *t = atom_expr2(&source, a, number);
    assert(!atom_is_exact_data(t));
    for (unsigned i = 0u; i < 40u; i++)
        t = atom_expr2(&source, t, t);
    size_t visited = 0;
    Atom *view = atom_map_syntax_view(&copy, t, map_float, &visited);
    assert(visited == 1u && view);
    assert(atom_occurrence_weight(view, one_occurrence) == (UINT64_C(1) << 42) - 1u);
    for (unsigned i = 0u; i < 40u; i++) {
        assert(view->expr.elems[0] == view->expr.elems[1]);
        view = view->expr.elems[0];
    }
    assert(view->expr.elems[0] == a && view->expr.elems[1]->ground.fval == 1.0);
    assert(number->ground.fval == 1.25);
    arena_free(&source);
    assert(owned->expr.elems[0]->expr.elems[0]->ground.ival == 7);
    assert(owned->expr.elems[2]->expr.elems[0]->ground.ival == 11);
    arena_free(&copy);
}

/* The two roots unfold to exponentially many occurrences; hashing reads
 * their shared physical nodes once, without recursive C calls. */
static void shared_hash_case(void) {
    Arena arena;
    arena_init_detached(&arena);
    Atom *left = atom_int(&arena, 7), *right = atom_int(&arena, 7);
    for (unsigned depth = 0u; depth < 4096u; depth++) {
        left = atom_expr2(&arena, left, left);
        right = atom_expr2(&arena, right, right);
    }
    uint64_t first, second;
    assert(atom_spread_hash(left, &first) && atom_spread_hash(right, &second));
    assert(first == second);
    assert(atom_occurrence_weight(left, one_occurrence) == UINT64_MAX);
    arena_free(&arena);
}

static void rational_cases(Arena *arena) {
    Atom *a = cyclic_value(arena, false, 1);
    Atom *b = cyclic_value(arena, true, 1);
    Atom *c = cyclic_value(arena, false, 2);
    {
        assert(term_graph_value_compare(a, b) == CETTA_TERM_ORDER_EQUAL);
        assert(term_graph_value_compare(a, c) == CETTA_TERM_ORDER_LESS);
        assert(term_graph_value_compare(c, b) == CETTA_TERM_ORDER_GREATER);
    }
    Atom *zero = atom_int(arena, 0), *one = atom_int(arena, 1);
    assert(term_graph_value_compare(atom_expr2(arena, a, zero),
        atom_expr2(arena, b, one)) == CETTA_TERM_ORDER_LESS);

    CettaTermGraph *crossed = term_graph_new();
    assert(crossed);
    SymbolId name = symbol_intern_cstr(g_symbols, "s");
    uint32_t x = term_graph_add_compound(crossed, name, 2u);
    uint32_t y = term_graph_add_compound(crossed, name, 2u);
    uint32_t z = term_graph_add_leaf(crossed, zero);
    uint32_t o = term_graph_add_leaf(crossed, one);
    assert(term_graph_set_child(crossed, x, 0u, y));
    assert(term_graph_set_child(crossed, x, 1u, z));
    assert(term_graph_set_child(crossed, y, 0u, x));
    assert(term_graph_set_child(crossed, y, 1u, o));
    assert(term_graph_seal(crossed));
    Atom *cx = term_graph_node_value(arena, crossed, x, NULL);
    Atom *cy = term_graph_node_value(arena, crossed, y, NULL);
    assert(term_graph_value_compare(cx, cy) ==
           CETTA_TERM_ORDER_INCOMPARABLE);
    assert(term_graph_value_compare(cy, cx) ==
           CETTA_TERM_ORDER_INCOMPARABLE);
    term_graph_release(crossed);

    Atom *deep_a = atom_expr2(arena, atom_expr2(arena, atom_int(arena, 9), zero), zero);
    Atom *deep_b = atom_expr2(arena, atom_expr2(arena, one, zero), zero);
    Atom *left = atom_expr2(arena, deep_a, zero);
    Atom *right = atom_expr2(arena, deep_b, atom_int(arena, 8));
    assert(term_graph_value_compare(left, right) ==
           CETTA_TERM_ORDER_GREATER);
}

static void carrier_environments(Arena *arena) {
    CettaTermGraph *graph = term_graph_new();
    assert(graph);
    uint32_t root = term_graph_add_compound(graph, symbol_intern_cstr(g_symbols, "f"), 2u);
    uint32_t parameter = term_graph_add_param(graph, 0u);
    assert(term_graph_set_child(graph, root, 0u, parameter));
    assert(term_graph_set_child(graph, root, 1u, root));
    assert(term_graph_seal(graph));
    Atom *zero[] = {atom_int(arena, 0)}, *one[] = {atom_int(arena, 1)};
    Atom *a = term_graph_node_value(arena, graph, root, zero);
    Atom *b = term_graph_node_value(arena, graph, root, one);
    Atom *left = atom_expr2(arena, a, a);
    Atom *right = atom_expr2(arena, a, b);
    {
        assert(term_graph_value_compare(left, right) == CETTA_TERM_ORDER_LESS);
        assert(term_graph_value_compare(right, left) == CETTA_TERM_ORDER_GREATER);
        /* An unbound graph node is not a closed value, even compared to itself. */
        Atom *unbound = atom_term_graph(arena, graph, parameter);
        assert(term_graph_value_compare(unbound, unbound) == CETTA_TERM_ORDER_INVALID);
    }
    term_graph_release(graph);
}

static void rational_order_laws(Arena *arena) {
    enum { COUNT = 48 };
    CettaTermGraph *graph = term_graph_new();
    assert(graph);
    for (unsigned i = 0u; i < COUNT; i++) {
        uint32_t node = i % 5u == 0u
            ? term_graph_add_leaf(graph, atom_int(arena, i % 3u))
            : term_graph_add_compound(graph, symbol_intern_cstr(g_symbols,
                i % 3u == 0u ? "f" : "g"), 2u);
        assert(node == i);
    }
    for (unsigned i = 0u; i < COUNT; i++) {
        if (i % 5u) {
            assert(term_graph_set_child(graph, i, 0u, next_random() % COUNT));
            assert(term_graph_set_child(graph, i, 1u, next_random() % COUNT));
        }
    }
    assert(term_graph_seal(graph));
    Atom *values[COUNT];
    for (unsigned i = 0u; i < COUNT; i++)
        values[i] = term_graph_node_value(arena, graph, i, NULL);
    for (unsigned i = 0u; i < 1200u; i++) {
        Atom *a = values[next_random() % COUNT];
        Atom *b = values[next_random() % COUNT];
        Atom *c = values[next_random() % COUNT];
        int ab = term_graph_value_compare(a, b);
        int ba = term_graph_value_compare(b, a);
        int bc = term_graph_value_compare(b, c);
        int ac = term_graph_value_compare(a, c);
        assert(ab >= -1 && ab <= 2);
        assert(ab == 2 ? ba == 2 : ab == -ba);
        if (ab <= 0 && bc <= 0)
            assert(ac <= 0);
        assert((ab == 0) == term_graph_value_eq(a, b, atom_eq));
    }
    term_graph_release(graph);
}

static Atom *loan_rewrite_leaf(Arena *arena, Atom *source, void *context) {
    (void)context;
    if (source->kind == ATOM_GROUNDED && source->ground.gkind == GV_INT)
        return atom_int(arena, source->ground.ival + 100);
    return atom_deep_copy(arena, source);
}

/* An independent owning-session route is both the reference and the
 * negative control for eliminating the transient heap container. */
static bool mapped_heap_reference(Arena *dst,Atom *const *sources,Atom **images,
    size_t count,AtomDeepCopyLeafMap map,void *context) {
    if(!dst || !map || (count && (!sources || !images)) ||
        count>SIZE_MAX/sizeof(*images)) return false;
    if(!count) return true;
    AtomDeepCopySession *session=atom_deep_copy_session_new_mapped(dst,map,context);
    if(!session) return false;
    bool ok=true;
    for(size_t i=0u;ok && i<count;i++) {
        images[i]=atom_deep_copy_session_copy(session,sources[i]);
        ok=images[i]!=NULL;
    }
    atom_deep_copy_session_free(session);
    return ok;
}

#ifdef CETTA_TEST_MAPPED_BATCH_HEAP_REFERENCE
bool __wrap_atom_deep_copy_terms_mapped(Arena *dst,Atom *const *sources,Atom **images,
    size_t count,AtomDeepCopyLeafMap map,void *context) {
    return mapped_heap_reference(dst,sources,images,count,map,context);
}
#endif

typedef struct {size_t integers;bool refuse;} BatchMapProbe;
static Atom *batch_map_leaf(Arena *arena,Atom *source,void *raw) {
    BatchMapProbe *probe=raw;
    if(source->kind==ATOM_GROUNDED && source->ground.gkind==GV_INT) {
        probe->integers++;
        if(probe->refuse && source->ground.ival==-1) return NULL;
        return atom_int(arena,source->ground.ival+100);
    }
    return atom_deep_copy(arena,source);
}

static void mapped_batch_cases(void) {
    Arena source,destination;arena_init(&source);arena_init(&destination);
    Atom *leaf=atom_int(&source,7);
    Atom *pair=atom_expr3(&source,atom_symbol(&source,"batch-pair"),leaf,leaf);
    Atom *outer=atom_expr2(&source,atom_symbol(&source,"batch-outer"),pair);
    Atom *roots[]={pair,outer,pair};Atom *images[3]={0};
    BatchMapProbe probe={0};
    test_runtime_stats_reset_counters();
    assert(atom_deep_copy_terms_mapped(&destination,roots,images,3u,batch_map_leaf,&probe));
    uint64_t batch_alloc=test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES);
    uint64_t batch_free=test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES);
    uint64_t batch_nodes=test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
    assert(probe.integers==1u && images[0]==images[2] && images[0]!=pair &&
        images[1]->expr.elems[1]==images[0] &&
        images[0]->expr.elems[1]==images[0]->expr.elems[2] &&
        images[0]->expr.elems[1]->ground.ival==107 && leaf->ground.ival==7);
    BatchMapProbe heap_probe={0};Atom *heap_images[3]={0};
    test_runtime_stats_reset_counters();
    assert(mapped_heap_reference(&destination,roots,heap_images,3u,batch_map_leaf,&heap_probe));
    uint64_t heap_alloc=test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES);
    uint64_t heap_free=test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES);
    if(!(heap_alloc>batch_alloc && heap_free>batch_free &&
        heap_alloc-batch_alloc==heap_free-batch_free &&
        batch_alloc==batch_free && heap_alloc==heap_free)) {
        fputs("FAIL: mapped batch retains transient heap session metadata\n",stderr);
        exit(1);
    }
    assert(test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE)==batch_nodes);
    assert(heap_probe.integers==1u && heap_images[0]==heap_images[2] &&
        heap_images[1]->expr.elems[1]==heap_images[0] && atom_eq(heap_images[0],images[0]));
    Atom *again=NULL;
    assert(atom_deep_copy_terms_mapped(&destination,images,&again,1u,batch_map_leaf,&probe));
    assert(again!=images[0] && again->expr.elems[1]->ground.ival==207 && probe.integers==2u);

    Atom *variable=atom_var_with_id(&source,"batch-x",var_id_from_base(3u));
    Atom *forms[]={atom_expr3(&source,atom_symbol(&source,"batch-f"),variable,variable),
                   atom_expr2(&source,atom_symbol(&source,"batch-g"),variable)};
    Atom *original=forms[0];
    assert(cetta_instantiate_frame_terms(&destination,forms,2u));
    Atom *fresh=forms[0]->expr.elems[1];
    assert(forms[0]!=original && fresh->kind==ATOM_VAR &&
        forms[0]->expr.elems[2]==fresh && forms[1]->expr.elems[1]==fresh &&
        !var_id_eq(fresh->var_id,variable->var_id));
    Atom *second[]={original};
    assert(cetta_instantiate_frame_terms(&destination,second,1u));
    assert(!var_id_eq(second[0]->expr.elems[1]->var_id,fresh->var_id));

    Atom *sentinel=atom_int(&destination,999);
    Atom *refused_roots[]={atom_int(&source,3),atom_int(&source,-1),atom_int(&source,5)};
    Atom *refused_images[]={sentinel,sentinel,sentinel};
    ArenaMark mark=arena_mark(&destination);
    probe=(BatchMapProbe){.refuse=true};
    assert(!atom_deep_copy_terms_mapped(&destination,refused_roots,refused_images,3u,
        batch_map_leaf,&probe));
    assert(probe.integers==2u && refused_images[0]->ground.ival==103 &&
        !refused_images[1] && refused_images[2]==sentinel && refused_roots[1]->ground.ival==-1);
    arena_reset(&destination,mark);
    assert(atom_deep_copy_terms_mapped(&destination,NULL,NULL,0u,batch_map_leaf,&probe));
    assert(!atom_deep_copy_terms_mapped(NULL,roots,images,1u,batch_map_leaf,&probe));
    assert(!atom_deep_copy_terms_mapped(&destination,NULL,images,1u,batch_map_leaf,&probe));
    assert(!atom_deep_copy_terms_mapped(&destination,roots,NULL,1u,batch_map_leaf,&probe));
    assert(!atom_deep_copy_terms_mapped(&destination,roots,images,1u,NULL,&probe));
    assert(!atom_deep_copy_terms_mapped(&destination,roots,images,SIZE_MAX,batch_map_leaf,&probe));
    arena_free(&source);
    assert(images[0]->expr.elems[1]->ground.ival==107 &&
        again->expr.elems[1]->ground.ival==207 && forms[1]->expr.elems[1]==fresh);
    arena_free(&destination);
    puts("PASS: local mapped batches preserve root sharing, fresh frame scopes, mapping and refused-prefix cleanup");
}

static Atom *loan_resolve_leaf(void *context, Atom *source) {
    Atom *replacement = context;
    return source->kind == ATOM_GROUNDED && source->ground.gkind == GV_INT
        ? replacement : source;
}

static void scoped_copy_loans(void) {
    Arena source, dying, work, published;
    arena_init(&source);
    arena_init(&dying);
    arena_init(&work);
    arena_init(&published);
    Atom *leaf = atom_int(&source, 7);
    Atom *shared = atom_expr3(&source, atom_symbol(&source, "loan"), leaf, leaf);
    assert(shared->flags & ATOM_FLAG_ARENA_CLOSED);
    uint32_t identity = source.identity;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(&work);
    assert(copy && atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    assert(!atom_deep_copy_session_forward_region(copy, &source, arena_mark(&source)));
    Atom *loan = atom_deep_copy_session_copy(copy, shared);
    assert(loan == shared && atom_deep_copy_session_copy(copy, shared) == loan);
    assert(!atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    assert(!atom_deep_copy_session_settled(copy, loan));
    assert(!atom_graph_is_closed_for_arena(&work, loan));
    atom_deep_copy_session_free(copy);

    Atom *mixed = atom_expr2(&source, shared, atom_int(&dying, 9));
    assert(!(mixed->flags & ATOM_FLAG_ARENA_CLOSED));
    copy = atom_deep_copy_session_new(&work);
    assert(copy && atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    Atom *copied = atom_deep_copy_session_copy(copy, mixed);
    assert(copied && copied != mixed && copied->expr.elems[0] == shared);
    assert(copied->expr.elems[1] != mixed->expr.elems[1]);
    assert(!(copied->flags & ATOM_FLAG_ARENA_CLOSED));
    atom_deep_copy_session_free(copy);
    arena_free(&dying);
    assert(copied->expr.elems[1]->ground.ival == 9);

    copy = atom_deep_copy_session_new_mapped(&work, loan_rewrite_leaf, NULL);
    assert(copy && !atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    Atom *mapped = atom_deep_copy_session_copy(copy, shared);
    assert(mapped && mapped->expr.elems[1]->ground.ival == 107);
    atom_deep_copy_session_free(copy);
    copy = atom_deep_copy_session_new(&work);
    atom_deep_copy_session_set_resolver(copy, loan_resolve_leaf, atom_int(&work, 31));
    assert(!atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    Atom *resolved = atom_deep_copy_session_copy(copy, shared);
    assert(resolved && resolved->expr.elems[1]->ground.ival == 31);
    atom_deep_copy_session_free(copy);
    copy = atom_deep_copy_session_new(&work);
    assert(copy && atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    atom_deep_copy_session_set_resolver(copy, loan_resolve_leaf, atom_int(&work, 43));
    resolved = atom_deep_copy_session_copy(copy, shared);
    assert(resolved && resolved->expr.elems[1]->ground.ival == 43);
    atom_deep_copy_session_free(copy);

    copy = atom_deep_copy_session_new(&work);
    assert(atom_deep_copy_session_forward_region(copy, &source, arena_mark(&source)));
    assert(!atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    atom_deep_copy_session_free(copy);
    copy = atom_deep_copy_session_new(&work);
    uint32_t invalid = 0u;
    assert(!atom_deep_copy_session_loan_arenas(copy, &invalid, 1u));
    Atom *owned = atom_deep_copy_session_copy(copy, shared);
    assert(owned && owned != shared && atom_graph_is_closed_for_arena(&work, owned));
    atom_deep_copy_session_free(copy);

    Arena older;
    arena_init(&older);
    arena_set_older_generation(&source, &older);
    Atom *generation = atom_expr2(&source, leaf, atom_int(&older, 83));
    assert(!(generation->flags & ATOM_FLAG_ARENA_CLOSED));
    assert(generation->structural_facts & ATOM_STRUCTURAL_GENERATION_CLOSED);
    copy = atom_deep_copy_session_new(&work);
    assert(atom_deep_copy_session_loan_arenas(copy, &identity, 1u));
    Atom *generation_copy = atom_deep_copy_session_copy(copy, generation);
    assert(generation_copy && generation_copy != generation &&
        generation_copy->expr.elems[1] != generation->expr.elems[1]);
    atom_deep_copy_session_free(copy);

    Atom *parent = atom_expr2(&work, loan, loan);
    assert(parent && !(parent->flags & ATOM_FLAG_ARENA_CLOSED));
    copy = atom_deep_copy_session_new(&published);
    Atom *escaped = atom_deep_copy_session_copy(copy, parent);
    assert(escaped && escaped != parent && escaped->expr.elems[0] != loan &&
        escaped->expr.elems[0] == escaped->expr.elems[1]);
    assert(atom_deep_copy_session_settled(copy, escaped));
    atom_deep_copy_session_free(copy);
    arena_free(&source);
    arena_free(&older);
    arena_free(&work);
    assert(escaped->expr.elems[0]->expr.elems[1]->ground.ival == 7 &&
        escaped->expr.elems[0]->expr.elems[1] == escaped->expr.elems[0]->expr.elems[2]);
    arena_free(&published);
    puts("PASS: scoped graph loans preserve aliases without certifying publication ownership");
}


typedef struct {
    const Atom *needle;
    const Atom *barrier;
    unsigned matches;
    unsigned expressions;
    bool stop;
} WalkObservation;

static bool walk_observe(const Atom *atom, void *opaque) {
    WalkObservation *seen = opaque;
    seen->expressions += atom->kind == ATOM_EXPR;
    seen->matches += atom == seen->needle;
    return seen->stop && atom == seen->needle;
}

static bool walk_value_barrier(const Atom *atom, void *opaque) {
    return atom == ((WalkObservation *)opaque)->barrier;
}

static void semantic_walk_barriers(Arena *arena) {
    Atom *needle = atom_symbol(arena, "walk-payload");
    Atom *quoted = atom_expr2(arena, atom_symbol(arena, "walk-quote"), needle);
    WalkObservation seen = {.needle = needle, .barrier = quoted, .stop = true};
    assert(!atom_tree_any_pruned(quoted, walk_observe, walk_value_barrier, &seen));
    assert(!seen.matches && !seen.expressions);
    assert(atom_tree_any(quoted, walk_observe, &seen));
    assert(seen.matches == 1u);

    Atom *mixed = atom_expr3(arena, atom_symbol(arena, "walk-pair"), quoted, needle);
    seen = (WalkObservation){.needle = needle, .barrier = quoted, .stop = true};
    assert(atom_graph_any_pruned(mixed, walk_observe, walk_value_barrier, &seen));
    assert(seen.matches == 1u && seen.expressions == 1u);

    Atom *shared = atom_expr2(arena, atom_symbol(arena, "walk-child"), needle);
    Atom *twice = atom_expr3(arena, atom_symbol(arena, "walk-pair"), shared, shared);
    seen = (WalkObservation){.needle = needle};
    assert(!atom_tree_any_pruned(twice, walk_observe, NULL, &seen));
    assert(seen.matches == 2u && seen.expressions == 3u);
    seen = (WalkObservation){.needle = needle};
    assert(!atom_graph_any_pruned(twice, walk_observe, NULL, &seen));
    assert(seen.matches == 1u && seen.expressions == 2u);

    Atom *dag = atom_int(arena, 0);
    for (unsigned depth = 0u; depth < 40u; depth++)
        dag = atom_expr3(arena, atom_symbol(arena, "walk-node"), dag, dag);
    seen = (WalkObservation){.needle = needle};
    assert(!atom_graph_any_pruned(dag, walk_observe, NULL, &seen));
    assert(seen.expressions == 40u && !seen.matches);
    seen = (WalkObservation){.needle = needle, .barrier = dag};
    assert(!atom_graph_any_pruned(dag, walk_observe, walk_value_barrier, &seen));
    assert(!seen.expressions && !seen.matches);
    puts("PASS: semantic walk barriers preserve data, tree occurrences and graph sharing");
}

int main(void) {
    SymbolTable symbols;
    Arena arena;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    semantic_walk_barriers(&arena);
    mapped_batch_cases();
    scoped_copy_loans();
    expression_boundary_cases(&arena);
    finite_cases(&arena);
    shared_case(24u);
    shared_case(100000u);
    active_pair_is_not_equal();
    rational_cases(&arena);
    carrier_environments(&arena);
    rational_order_laws(&arena);
    uniqueness_hash_domains(&arena);
    shared_hash_case();
    occurrence_copy_case();
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: finite and rational term orders preserve sharing, depth, equality and cyclic policy");
    return 0;
}
