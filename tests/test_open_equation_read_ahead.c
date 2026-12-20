/* Compile the actual worker here to exercise its private fetch and copy
 * primitives with real scans of a space and arena-owned values. */
#ifndef CETTA_OEM_READ_AHEAD_SOURCE
#define CETTA_OEM_READ_AHEAD_SOURCE "open_equation_machine.c"
#endif
#include <stdlib.h>
#include <stdbool.h>
/* Inject only the collector translation unit's fallible staging allocations.
 * The arena allocator and the rest of the engine keep their normal policy. */
static size_t collection_allocation_index,collection_refuse_at;
static bool collection_allocation_tracking;
static bool collection_allocation_refused(void) {
    return collection_allocation_tracking &&
        ++collection_allocation_index==collection_refuse_at;
}
static void *collection_malloc(size_t bytes) {
    return collection_allocation_refused() ? NULL : malloc(bytes);
}
static void *collection_calloc(size_t count,size_t bytes) {
    return collection_allocation_refused() ? NULL : calloc(count,bytes);
}
static void *collection_realloc(void *old,size_t bytes) {
    return collection_allocation_refused() ? NULL : realloc(old,bytes);
}
#define malloc collection_malloc
#define calloc collection_calloc
#define realloc collection_realloc
#include CETTA_OEM_READ_AHEAD_SOURCE
#undef malloc
#undef calloc
#undef realloc
#include "parser.h"
#include <assert.h>

static Atom *parse_boundary(Arena *arena, const char *text) {
    size_t position = 0u;
    Atom *atom = parse_sexpr(arena, text, &position);
    assert(atom);
    return atom;
}

typedef struct {
    unsigned references, final_releases;
} GcOwnerProbe;

static void gc_owner_retain(void *opaque) {
    ((GcOwnerProbe *)opaque)->references++;
}

static void gc_owner_release(void *opaque) {
    GcOwnerProbe *owner = opaque;
    assert(owner->references);
    if (--owner->references == 0u)
        owner->final_releases++;
}

static void test_collection_symbol_policy(void) {
    for (unsigned own_symbols = 0u; own_symbols < 2u; own_symbols++) {
        for (unsigned spelled = 0u; spelled < 2u; spelled++) {
#if !CETTA_MANAGED_SYMBOLS
            if (spelled)
                continue;
#endif
            Arena source, target;
            arena_init(&source);
            arena_init(&target);
            arena_set_own_symbols(&target, own_symbols != 0u);
            char text[96];
            snprintf(text, sizeof(text), "gc-symbol-policy-%u-%u",
                     own_symbols, spelled);
            Atom *symbol = spelled
                ? atom_symbol_data_n(&source, text, (uint32_t)strlen(text))
                : atom_symbol(&source, text);
            if (spelled)
                assert(atom_symbol_is_spelled(symbol));
            SymbolId id = atom_symbol_current_id(symbol);
            if (spelled)
                assert(id == SYMBOL_ID_NONE);
            CettaOpenEquationCursor cursor = {0};
            OemCollect collect = {.from_identity = source.identity, .to = &target};
            assert(oem_trace_atom(&cursor, &collect, symbol));
            /* The collector starts copying with a fresh alias table. */
            free(collect.keys);
            free(collect.values);
            collect.keys = NULL;
            collect.values = NULL;
            collect.cap = collect.len = 0u;
            Atom *copy = oem_collect_atom(&cursor, &collect, symbol);
            assert(copy && copy->kind == ATOM_SYMBOL && atom_symbol_current_id(copy) == id);
            assert(copy == oem_collect_atom(&cursor, &collect, symbol));
            if (spelled)
                assert(atom_symbol_is_spelled(symbol));
            if (own_symbols || spelled)
                assert(copy->arena_id == target.identity);
            else
                assert(copy == atom_symbol_canonical(id));
            arena_free(&source);
            assert(copy->kind == ATOM_SYMBOL && atom_symbol_equals_cstr(copy, text));
            arena_free(&target);
            free(collect.keys);
            free(collect.values);
            free(cursor.walk);
        }
    }
    puts("PASS: collection preserves canonical and owned symbol policies with shared aliases");
}

static void test_collection_leaf_ownership(void) {
    Arena source, target;
    arena_init(&source);
    arena_init(&target);
    CETTA_FRAME_IDENTITY_SCOPE(epoch);
    CettaOpenEquationCursor cursor = {
        .epoch = cetta_frame_identity_scope_fresh(&epoch),
    };
    enum { PAYLOAD = 65536, LINKS = 128 };
    char bytes[PAYLOAD];
    memset(bytes, 'q', sizeof(bytes));
    bytes[37] = '\0';
    Atom *string = atom_string_n(&source, bytes, sizeof(bytes));
    Atom *children[LINKS];
    for (unsigned i = 0u; i < LINKS; i++)
        children[i] = string;
    Atom *graph = atom_expr(&source, children, LINKS);
    Atom *plain = atom_int(&source, 17);
    double negative_zero = -0.0;
    Atom *floating = atom_float(&source, negative_zero);
    Atom *truth = atom_bool(&source, true);
    Atom *name = parse_boundary(&source, "(gc-name 77)");
    Atom *variable = atom_var_with_name_key(&source, name, fresh_var_id());
    VarId variable_id = variable->var_id;
    GcOwnerProbe first = {0}, second = {0};
    Atom *managed = atom_native_handle_identifier(&source, 42, &first,
        gc_owner_retain, gc_owner_release);
    Atom *other = atom_native_handle_identifier(&source, 42, &second,
        gc_owner_retain, gc_owner_release);
    Atom *marked = atom_he_evaluated_copy(&source,
        atom_expr2(&source, plain, managed));
    assert(atom_is_he_evaluated(marked));
    Atom *roots[] = {graph, plain, floating, truth, variable, managed, other, marked};
    OemCollect collect = {.from_identity = source.identity, .to = &target,
                          .first_cap = 16u, .record = true};
    for (unsigned i = 0u; i < sizeof(roots) / sizeof(*roots); i++)
        assert(oem_trace_atom(&cursor, &collect, roots[i]));
    /* A declined trace must restore both forwarding fields and spelling. */
    oem_collect_decline(&collect, NULL, NULL, NULL, NULL, NULL, NULL, NULL);
    for (unsigned i = 0u; i < sizeof(roots) / sizeof(*roots); i++)
        assert(roots[i]->name_key == (roots[i] == variable ? name : NULL));
    assert(atom_is_he_evaluated(marked));
    assert(first.references == 1u && second.references == 1u);
    collect = (OemCollect){.from_identity = source.identity, .to = &target,
                           .first_cap = 16u, .record = true};
    for (unsigned i = 0u; i < sizeof(roots) / sizeof(*roots); i++)
        assert(oem_trace_atom(&cursor, &collect, roots[i]));
    /* The real collector finishes tracing before starting its copy table. */
    free(collect.keys);
    free(collect.values);
    free(collect.marked);
    collect.keys = NULL;
    collect.values = NULL;
    collect.marked = NULL;
    collect.cap = collect.len = 0u;
    collect.marked_len = collect.marked_cap = 0u;
    size_t before = arena_accounted_live_bytes(&target);
    Atom *moved_graph = oem_collect_atom(&cursor, &collect, graph);
    assert(moved_graph && moved_graph->expr.len == LINKS);
    assert(arena_accounted_live_bytes(&target) - before <=
        sizeof(bytes) + 1u + (LINKS + 4u) * sizeof(Atom) + LINKS * sizeof(Atom *));
    for (unsigned i = 0u; i < LINKS; i++)
        assert(moved_graph->expr.elems[i] == moved_graph->expr.elems[0]);
    Atom *moved_plain = oem_collect_atom(&cursor, &collect, plain);
    assert(moved_plain == oem_collect_atom(&cursor, &collect, plain));
    Atom *moved_float = oem_collect_atom(&cursor, &collect, floating);
    Atom *moved_truth = oem_collect_atom(&cursor, &collect, truth);
    Atom *moved_variable = oem_collect_atom(&cursor, &collect, variable);
    assert(moved_variable && moved_variable->kind == ATOM_VAR &&
           var_id_eq(moved_variable->var_id, variable_id) &&
           moved_variable->name_key && atom_eq(moved_variable->name_key, name));
    assert(moved_variable == oem_collect_atom(&cursor, &collect, variable));
    Atom *moved_managed = oem_collect_atom(&cursor, &collect, managed);
    Atom *moved_other = oem_collect_atom(&cursor, &collect, other);
    assert(moved_managed == oem_collect_atom(&cursor, &collect, managed));
    assert(atom_native_handle_identifier_matches(moved_managed, &first,
        gc_owner_retain, gc_owner_release));
    assert(atom_native_handle_identifier_matches(moved_other, &second,
        gc_owner_retain, gc_owner_release));
    Atom *marked_copy = oem_collect_atom(&cursor, &collect, marked);
    assert(atom_is_he_evaluated(marked_copy));
    assert(marked_copy->expr.elems[0] == moved_plain &&
           marked_copy->expr.elems[1] == moved_managed);
    arena_free(&source);
    assert(first.references == 1u && second.references == 1u);
    assert(first.final_releases == 0u && second.final_releases == 0u);
    assert(moved_graph->expr.elems[0]->ground.slen == sizeof(bytes) &&
           memcmp(moved_graph->expr.elems[0]->ground.sval, bytes, sizeof(bytes)) == 0);
    assert(moved_plain->ground.gkind == GV_INT && moved_plain->ground.ival == 17);
    assert(moved_float->ground.gkind == GV_FLOAT &&
           memcmp(&moved_float->ground.fval, &negative_zero, sizeof(double)) == 0);
    assert(moved_truth->ground.gkind == GV_BOOL && moved_truth->ground.bval);
    assert(moved_variable->name_key->expr.elems[1]->ground.ival == 77);
    arena_free(&target);
    assert(first.references == 0u && second.references == 0u);
    assert(first.final_releases == 1u && second.final_releases == 1u);
    free(collect.keys);
    free(collect.values);
    free(cursor.walk);
    free(cursor.resolve_stack);
    free(cursor.resolve_results);
    puts("PASS: collection preserves leaf aliases, large shared bytes, variable spelling, managed owners and HE marks");
}

static size_t test_collection_staging_refusal(size_t refuse) {
    CettaOpenEquationCursor cursor={0};arena_init(&cursor.region);
    GcOwnerProbe owner={0};
    Atom *left=atom_symbol_data_n(&cursor.region,"staged-left",11u);
    Atom *right=atom_symbol_data_n(&cursor.region,"staged-right",12u);
    Atom *held=atom_native_handle_identifier(&cursor.region,42,&owner,
        gc_owner_retain,gc_owner_release);
    Atom *root=atom_expr3(&cursor.region,left,right,held);
    cursor.destination=root;
    collection_allocation_index=0u;collection_refuse_at=refuse;
    collection_allocation_tracking=true;
    bool complete=oem_collect_generation(&cursor,0u,false,true,true);
    collection_allocation_tracking=false;
    size_t reached=collection_allocation_index;
    if(!refuse)assert(complete);
    if(refuse)assert(reached>=refuse);
    if(complete) {
        assert(cursor.old_ready && cursor.stats.collections==1u);
        assert(atom_is_symbol(cursor.destination->expr.elems[0],"staged-left"));
        assert(atom_is_symbol(cursor.destination->expr.elems[1],"staged-right"));
        assert(atom_native_handle_identifier_matches(cursor.destination->expr.elems[2],
            &owner,gc_owner_retain,gc_owner_release));
    } else {
        /* No new root/generation is published. This does not claim that the
         * failed cursor can resume: temporary forwarding headers may change. */
        assert(cursor.destination==root && !cursor.old_ready && !cursor.stats.collections);
        assert(atom_is_symbol(left,"staged-left") && atom_is_symbol(right,"staged-right"));
    }
    assert(owner.references==1u && !owner.final_releases);
    if(cursor.old_ready)arena_free(&cursor.old);
    arena_free(&cursor.region);
    assert(!owner.references && owner.final_releases==1u);
    free(cursor.walk);free(cursor.resolve_stack);free(cursor.resolve_results);
    return reached;
}

static void test_collection_ordered_roots(void) {
    Arena source,target;arena_init(&source);arena_init(&target);
    Atom *left=atom_symbol_data_n(&source,"left-label",10u);
    Atom *right=atom_symbol_data_n(&source,"right-label",11u);
    Atom *a=atom_expr3(&source,left,right,left);
    Atom *b=atom_expr2(&source,right,a);
    Atom **roots=arena_alloc(&source,3u*sizeof(*roots));assert(roots);
    roots[0]=a;roots[1]=a;roots[2]=b;
    CettaOpenEquationCursor cursor={0};
    OemCollect collect={.from_identity=source.identity,.to=&target};
    for(unsigned i=0u;i<3u;i++) assert(oem_trace_atom(&cursor,&collect,roots[i]));
    free(collect.keys);free(collect.values);
    collect.keys=NULL;collect.values=NULL;collect.cap=collect.len=0u;
    bool ok=true;
    Atom **moved=oem_collect_slots(&cursor,&collect,roots,3u,false,&ok);
    assert(ok && moved && moved[0]==moved[1] && moved[0]!=moved[2]);
    assert(moved[0]->expr.len==3u && moved[2]->expr.len==2u);
    assert(moved[0]->expr.elems[0]==moved[0]->expr.elems[2]);
    assert(moved[2]->expr.elems[0]==moved[0]->expr.elems[1]);
    assert(moved[2]->expr.elems[1]==moved[0]);
    arena_free(&source);
    assert(atom_is_symbol(moved[0]->expr.elems[0],"left-label"));
    assert(atom_is_symbol(moved[0]->expr.elems[1],"right-label"));
    arena_free(&target);free(collect.keys);free(collect.values);
    free(cursor.walk);free(cursor.resolve_stack);free(cursor.resolve_results);
    puts("PASS: collection preserves ordered roots, duplicate occurrences and labelled shared children");
}

typedef struct {
    CettaOpenEquationProgram *program;
    unsigned worker_index;
    bool ok;
} OemPoolWorkerArg;

static CettaOpenEquationProgram *oem_pool_test_build_program(Space *space, Arena *arena) {
    CettaOpenEquationProgram *prog = calloc(1u, sizeof(*prog));
    assert(prog);
    atomic_init(&prog->refs, 1u);
    prog->space = space;
    prog->spelling = symbol_intern_cstr(g_symbols, "pool-cell");

    /* Two equations for (pool-rel $x):
     *   eq 0: returns (pair $x 1)
     *   eq 1: returns (pair $x 2) */
    Atom *sym_pair = atom_symbol(arena, "pair");
    Atom *one = atom_int(arena, 1);
    Atom *two = atom_int(arena, 2);

    prog->templates = calloc(6u, sizeof(*prog->templates));
    prog->template_len = 6u;
    prog->template_children = calloc(6u, sizeof(*prog->template_children));
    prog->template_child_len = 6u;
    /* 0: literal pair, 1: slot 0, 2: literal 1, 3: literal 2 */
    prog->templates[0] = (OemTemplate){.kind = OEM_T_LITERAL, .literal = sym_pair};
    prog->templates[1] = (OemTemplate){.kind = OEM_T_SLOT, .slot = 0u};
    prog->templates[2] = (OemTemplate){.kind = OEM_T_LITERAL, .literal = one};
    prog->templates[3] = (OemTemplate){.kind = OEM_T_LITERAL, .literal = two};
    /* 4: (pair $x 1), 5: (pair $x 2) */
    prog->template_children[0] = 0u; prog->template_children[1] = 1u; prog->template_children[2] = 2u;
    prog->template_children[3] = 0u; prog->template_children[4] = 1u; prog->template_children[5] = 3u;
    prog->templates[4] = (OemTemplate){.kind = OEM_T_BUILD, .first = 0u, .count = 3u};
    prog->templates[5] = (OemTemplate){.kind = OEM_T_BUILD, .first = 3u, .count = 3u};

    prog->ops = calloc(2u, sizeof(*prog->ops));
    prog->op_len = 2u;
    prog->ops[0] = (OemMatchOp){.kind = OEM_M_BIND, .reg = 0u, .operand = 0u};
    prog->ops[1] = (OemMatchOp){.kind = OEM_M_BIND, .reg = 0u, .operand = 0u};

    prog->steps = calloc(2u, sizeof(*prog->steps));
    prog->step_len = 2u;
    prog->steps[0] = (OemStep){.kind = OEM_S_RET};
    prog->steps[1] = (OemStep){.kind = OEM_S_RET};

    prog->equations = calloc(2u, sizeof(*prog->equations));
    prog->equation_len = 2u;
    prog->equations[0] = (OemEquation){
        .first_op = 0u, .op_count = 1u, .register_count = 1u, .slot_count = 1u,
        .first_step = 0u, .dest_kind = OEM_DEST_UNIFY, .destination = 4u,
    };
    prog->equations[1] = (OemEquation){
        .first_op = 1u, .op_count = 1u, .register_count = 1u, .slot_count = 1u,
        .first_step = 1u, .dest_kind = OEM_DEST_UNIFY, .destination = 5u,
    };

    prog->relations = calloc(1u, sizeof(*prog->relations));
    prog->relation_len = 1u;
    prog->relations[0] = (OemRelation){
        .head = symbol_intern_cstr(g_symbols, "pool-rel"),
        .arity = 1u,
        .first_equation = 0u,
        .equation_count = 2u,
    };
    return prog;
}

static bool oem_pool_check_pair(Atom *ans, Atom *expected_x, int64_t expected_tag) {
    return ans && ans->kind == ATOM_EXPR && ans->expr.len == 3u &&
           ans->expr.elems[1] && atom_eq(ans->expr.elems[1], expected_x) &&
           ans->expr.elems[2] && ans->expr.elems[2]->kind == ATOM_GROUNDED &&
           ans->expr.elems[2]->ground.gkind == GV_INT &&
           ans->expr.elems[2]->ground.ival == expected_tag;
}

static void *oem_pool_worker_fn(void *raw) {
    OemPoolWorkerArg *arg = (OemPoolWorkerArg *)raw;
    Arena ans_arena;
    arena_init_detached(&ans_arena);
    bool ok = true;
    CettaFrameIdentity prev_epoch = CETTA_FRAME_IDENTITY_NONE;
    CettaOpenEquationCursor *first_ptr = NULL;

    cetta_open_equation_cursor_pool_enter();
    for (unsigned i = 0u; i < 150u && ok; i++) {
        Atom *qvar = atom_var_with_id(&ans_arena, "wvar",
            var_id_from_base(UINT64_C(50000) + arg->worker_index * 1000u + i));
        Atom *args[1] = {qvar};
        Atom *qvars[1] = {qvar};
        CettaOpenEquationCursor *c = cetta_open_equation_cursor_open(
            arg->program, &ans_arena, args, 1u, NULL, qvars, 1u, NULL);
        if (!c) { ok = false; break; }
        if (!first_ptr) first_ptr = c;
        else ok = ok && (c == first_ptr);
        /* Strictly fresh generational frame identity on every firing. */
        ok = ok && !cetta_frame_identity_is_none(c->epoch) &&
             (cetta_frame_identity_is_none(prev_epoch) ||
              !cetta_frame_identity_eq(c->epoch, prev_epoch));
        ok = ok && c->cell_name_len >= 1u &&
             cetta_frame_identity_eq(
                 var_epoch_suffix(c->cell_names[0]->var_id), c->epoch);
        prev_epoch = c->epoch;

        CettaCallOutcome out1 = cetta_call_failure(), out2 = cetta_call_failure();
        Atom **qv1 = NULL, **qv2 = NULL;
        CettaOpenEquationStep s1 = cetta_open_equation_cursor_next(c, qvars, &out1, &qv1);
        CettaOpenEquationStep s2 = cetta_open_equation_cursor_next(c, qvars, &out2, &qv2);
        CettaOpenEquationStep s3 = cetta_open_equation_cursor_next(c, qvars, &out2, &qv2);
        ok = ok && s1 == CETTA_OPEN_EQUATION_ANSWER &&
             s2 == CETTA_OPEN_EQUATION_ANSWER &&
             s3 == CETTA_OPEN_EQUATION_EXHAUSTED &&
             oem_pool_check_pair(out1.term, qvar, 1) &&
             oem_pool_check_pair(out2.term, qvar, 2);
        cetta_open_equation_cursor_close(c);
        arena_reset(&ans_arena, (ArenaMark){0});
    }
    ok = ok && g_oem_cursor_pool.len == 1u;
    cetta_open_equation_cursor_pool_leave();
    ok = ok && g_oem_cursor_pool.len == 0u && g_oem_cursor_pool.head == NULL;
    arena_free(&ans_arena);
    arg->ok = ok;
    return NULL;
}

static void test_open_equation_cursor_pool_freshness_and_bounds(void) {
    Arena prog_arena, answer_arena;
    arena_init_detached(&prog_arena);
    arena_init_detached(&answer_arena);
    Space space;
    space_init(&space);
    CettaOpenEquationProgram *prog = oem_pool_test_build_program(&space, &prog_arena);

    /* 1. Outside evaluation scope: cursors are freed immediately, never parked. */
    assert(g_oem_cursor_pool.scope_depth == 0u && g_oem_cursor_pool.len == 0u);
    {
        Atom *q = atom_var_with_id(&answer_arena, "out_q", var_id_from_base(101u));
        Atom *args[1] = {q}, *qvars[1] = {q};
        CettaOpenEquationCursor *c = cetta_open_equation_cursor_open(
            prog, &answer_arena, args, 1u, NULL, qvars, 1u, NULL);
        assert(c != NULL);
        cetta_open_equation_cursor_close(c);
        assert(g_oem_cursor_pool.len == 0u && g_oem_cursor_pool.head == NULL);
    }

    /* 2. Inside nested scope: reuse, fresh epoch, reset_epoch advance, clean tables. */
    cetta_open_equation_cursor_pool_enter();
    cetta_open_equation_cursor_pool_enter();

    Atom *q1 = atom_var_with_id(&answer_arena, "q1", var_id_from_base(201u));
    Atom *args1[1] = {q1}, *qvars1[1] = {q1};
    CettaOpenEquationCursor *c1 = cetta_open_equation_cursor_open(
        prog, &answer_arena, args1, 1u, NULL, qvars1, 1u, NULL);
    assert(c1 != NULL);
    CettaFrameIdentity epoch1 = c1->epoch;
    uint64_t region_reset1 = c1->region.reset_epoch;
    uint64_t names_reset1 = c1->names.reset_epoch;
    /* Dirty scratch/stamp tables + oversize allocation to verify trim & zeroing. */
    assert(oem_reserve_zeroed((void **)&c1->cell_seen, &c1->cell_seen_cap, 8u, sizeof(uint32_t)));
    c1->cell_seen[0] = 777u;
    c1->cell_seen_stamp = 777u;
    assert(oem_reserve((void **)&c1->walk, &c1->walk_cap, 512u, sizeof(Atom *)));
    (void)arena_alloc(&c1->region, 64u * 1024u); /* > OEM_POOLED_REGION_SPARE_CAP */
    CettaCallOutcome out1 = cetta_call_failure();
    Atom **qv1 = NULL;
    assert(cetta_open_equation_cursor_next(c1, qvars1, &out1, &qv1) == CETTA_OPEN_EQUATION_ANSWER);
    assert(oem_pool_check_pair(out1.term, q1, 1));
    cetta_open_equation_cursor_close(c1);
    assert(g_oem_cursor_pool.len == 1u);
    /* Old frame identity must be truly retired (cannot be retained). */
    assert(!cetta_frame_identity_retain(epoch1));
    /* Retained answer in answer_arena must survive cursor park & arena poisoning. */
    assert(oem_pool_check_pair(out1.term, q1, 1));

    Atom *q2 = atom_var_with_id(&answer_arena, "q2", var_id_from_base(202u));
    Atom *args2[1] = {q2}, *qvars2[1] = {q2};
    CettaOpenEquationCursor *c2 = cetta_open_equation_cursor_open(
        prog, &answer_arena, args2, 1u, NULL, qvars2, 1u, NULL);
    assert(c2 == c1); /* reused parked cursor */
    assert(!cetta_frame_identity_eq(c2->epoch, epoch1)); /* fresh generational identity */
    assert(c2->region.reset_epoch > region_reset1);
    assert(c2->names.reset_epoch > names_reset1);
    assert(c2->region.spare_bytes <= OEM_POOLED_REGION_SPARE_CAP);
    assert(c2->walk == NULL && c2->walk_cap == 0u); /* oversized array trimmed */
    assert(c2->cell_seen && c2->cell_seen[0] == 0u && c2->cell_seen_stamp == 0u);
    assert(c2->cell_name_len >= 1u &&
           cetta_frame_identity_eq(var_epoch_suffix(c2->cell_names[0]->var_id), c2->epoch));

    /* 3. Interleaved concurrent cursors: open c3 while c2 is paused mid-stream. */
    CettaCallOutcome c2_a1 = cetta_call_failure();
    Atom **c2_qv = NULL;
    assert(cetta_open_equation_cursor_next(c2, qvars2, &c2_a1, &c2_qv) == CETTA_OPEN_EQUATION_ANSWER);
    assert(oem_pool_check_pair(c2_a1.term, q2, 1));

    Atom *q3 = atom_var_with_id(&answer_arena, "q3", var_id_from_base(203u));
    Atom *args3[1] = {q3}, *qvars3[1] = {q3};
    CettaOpenEquationCursor *c3 = cetta_open_equation_cursor_open(
        prog, &answer_arena, args3, 1u, NULL, qvars3, 1u, NULL);
    assert(c3 != NULL && c3 != c2 && !cetta_frame_identity_eq(c3->epoch, c2->epoch));
    CettaCallOutcome c3_a1 = cetta_call_failure();
    Atom **c3_qv = NULL;
    assert(cetta_open_equation_cursor_next(c3, qvars3, &c3_a1, &c3_qv) == CETTA_OPEN_EQUATION_ANSWER);
    assert(oem_pool_check_pair(c3_a1.term, q3, 1));
    cetta_open_equation_cursor_close(c3); /* parks c3 while c2 is still paused */

    /* Resume c2 and verify second answer + previously retained answers stay intact. */
    CettaCallOutcome c2_a2 = cetta_call_failure();
    assert(cetta_open_equation_cursor_next(c2, qvars2, &c2_a2, &c2_qv) == CETTA_OPEN_EQUATION_ANSWER);
    assert(oem_pool_check_pair(c2_a2.term, q2, 2));
    assert(cetta_open_equation_cursor_next(c2, qvars2, &c2_a2, &c2_qv) == CETTA_OPEN_EQUATION_EXHAUSTED);
    assert(oem_pool_check_pair(c2_a1.term, q2, 1));
    assert(oem_pool_check_pair(c3_a1.term, q3, 1));
    cetta_open_equation_cursor_close(c2);

    /* 4. Bounded pool cap: opening and closing 40 simultaneous cursors caps at 32. */
    CettaOpenEquationCursor *burst[40];
    for (unsigned i = 0u; i < 40u; i++) {
        burst[i] = cetta_open_equation_cursor_open(
            prog, &answer_arena, args1, 1u, NULL, qvars1, 1u, NULL);
        assert(burst[i] != NULL);
    }
    for (unsigned i = 0u; i < 40u; i++)
        cetta_open_equation_cursor_close(burst[i]);
    assert(g_oem_cursor_pool.len == OEM_CURSOR_POOL_MAX);

    /* 5. Nested leave retains; outermost leave drains completely to zero. */
    cetta_open_equation_cursor_pool_leave();
    assert(g_oem_cursor_pool.len == OEM_CURSOR_POOL_MAX);
    cetta_open_equation_cursor_pool_leave();
    assert(g_oem_cursor_pool.len == 0u && g_oem_cursor_pool.head == NULL);

    /* 6. Multithreaded isolation: 4 workers concurrently reusing thread-local pools. */
    pthread_t workers[4];
    OemPoolWorkerArg wargs[4];
    for (unsigned w = 0u; w < 4u; w++) {
        wargs[w] = (OemPoolWorkerArg){.program = prog, .worker_index = w, .ok = false};
        assert(pthread_create(&workers[w], NULL, oem_pool_worker_fn, &wargs[w]) == 0);
    }
    for (unsigned w = 0u; w < 4u; w++) {
        pthread_join(workers[w], NULL);
        assert(wargs[w].ok);
    }

    cetta_open_equation_program_release(prog);
    space_free(&space);
    arena_free(&answer_arena);
    arena_free(&prog_arena);
    puts("PASS: cursor pool preserves fresh frame identities, bounded retention, interleaved survival, outermost drain, and thread isolation");
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    test_collection_symbol_policy();
    test_collection_ordered_roots();
    test_collection_leaf_ownership();
    size_t allocations=test_collection_staging_refusal(0u);
    assert(allocations>0u);
    for(size_t at=1u;at<=allocations;at++)test_collection_staging_refusal(at);
    printf("PASS: %zu collector staging refusals publish no partial root and balance ownership\n",allocations);
    Arena persistent, source;
    arena_init(&persistent);
    arena_init(&source);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space space;
    space_init_with_universe(&space, &universe);
    /* Select the existing eager representation for this small fixture. */
    space.dense_from_first = true;
    Atom *warm = parse_boundary(&source, "(read-ahead-boundary-atom 0 (bad -1))");
    assert(space_admit_atom(&space, &source, warm));
    AtomId warm_id = term_universe_lookup_atom_id(&universe, warm);
    assert(warm_id != CETTA_ATOM_ID_NONE);
    enum { ATOMS = 512 };
    for (unsigned atom_index = 0u; atom_index < ATOMS; atom_index++) {
        char text[96];
        snprintf(text, sizeof(text), "(read-ahead-boundary-atom 0 (bad %u))", atom_index);
        assert(space_admit_atom(&space, &source, parse_boundary(&source, text)));
    }
    assert(space_remove_atom_id(&space, warm_id));
    Atom *coarse = parse_boundary(&source, "(read-ahead-boundary-atom $key $value)");
    Atom *pattern = parse_boundary(&source, "(read-ahead-boundary-atom 0 (wanted $x))");
    OemLazyAtoms lazy = {0};
    assert(space_match_scan_open(&lazy.scan, &space, &source, coarse,
                                 SPACE_MATCH_SCAN_INDEX_ORDER, NULL) ==
           SPACE_MATCH_CURSOR_READY);
    assert(space_match_scan_universe(&lazy.scan) == &universe);
    assert(space_dense_facts(&space) == ATOMS);
    assert(space_match_scan_lends_kept(&lazy.scan));
    CettaOpenEquationCursor cursor = {0};
    uint64_t examined = 0u;
    for (unsigned offered = 0u; offered < ATOMS / 33u; offered++) {
        assert(oem_lazy_atoms_fetch(&cursor, &lazy, pattern));
        examined += 33u;
        assert(cursor.stats.match_candidates == examined);
        assert(lazy.next.id == CETTA_ATOM_ID_NONE &&
               lazy.next.kept == examined - 1u);
    }
    assert(!oem_lazy_atoms_fetch(&cursor, &lazy, pattern));
    assert(cursor.stats.match_candidates == ATOMS);
    assert(!oem_lazy_atoms_fetch(&cursor, &lazy, pattern));
    assert(cursor.stats.match_candidates == ATOMS);
    space_match_scan_release(&lazy.scan);
    lazy = (OemLazyAtoms){0};
    assert(space_match_scan_open(&lazy.scan, &space, &source, coarse,
                                 SPACE_MATCH_SCAN_INDEX_ORDER, NULL) ==
           SPACE_MATCH_CURSOR_READY);
    cursor = (CettaOpenEquationCursor){0};
    assert(oem_lazy_atoms_fetch(&cursor, &lazy, NULL));
    assert(lazy.next.id == CETTA_ATOM_ID_NONE && lazy.next.kept == 0u);
    assert(cursor.stats.match_candidates == 1u);
    space_match_scan_release(&lazy.scan);
    space_free(&space);

    space_init_with_universe(&space, &universe);
    Atom *ordinary = parse_boundary(&source, "stored-atom");
    AtomId id = term_universe_store_atom_id(&universe, NULL, ordinary);
    assert(id != CETTA_ATOM_ID_NONE);
    space_add_atom_id(&space, id);
    lazy = (OemLazyAtoms){0};
    assert(space_match_scan_open(&lazy.scan, &space, &source,
                                 parse_boundary(&source, "$any-atom"),
                                 SPACE_MATCH_SCAN_INDEX_ORDER, NULL) ==
           SPACE_MATCH_CURSOR_READY);
    cursor = (CettaOpenEquationCursor){0};
    assert(oem_lazy_atoms_fetch(&cursor, &lazy, pattern));
    assert(lazy.next.id == id && lazy.next.kept == SIZE_MAX);
    assert(cursor.stats.match_candidates == 1u);
    assert(!oem_lazy_atoms_fetch(&cursor, &lazy, pattern));
    assert(cursor.stats.match_candidates == 1u);
    space_match_scan_release(&lazy.scan);
    space_free(&space);
    test_open_equation_cursor_pool_freshness_and_bounds();
    term_universe_free(&universe);
    arena_free(&source);
    arena_free(&persistent);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: stored atoms take one fetch; rejected kept atoms screen 32 and return the 33rd unfiltered with exact candidate accounting");
    return 0;
}
