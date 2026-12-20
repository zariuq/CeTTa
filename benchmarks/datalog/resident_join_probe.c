#define _POSIX_C_SOURCE 200809L
#include "native/rule_components/rc_cetta_resident.h"
#include "program.h"

#include <assert.h>
#include <inttypes.h>
#include <time.h>

typedef struct {
    size_t relation;
    const bool *bound;
} InputView;

typedef struct {
    size_t relation;
    TbList (*query)(dl_Ctx *);
} Output;

#include "layout.h"
#include "resident-layout.h"

typedef struct { SymbolId value[3]; } Answer;

typedef struct {
    Answer *values;
    size_t count, capacity;
} Answers;

typedef struct {
    dl_Ctx context;
    RcResident input;
    const SymbolId *heads;
    uint16_t cell, leaf, branch;
    bool ok;
    uint64_t lookups, rows;
} ResidentProvider;

typedef struct {
    ResidentProvider *provider;
    unsigned mask;
    TbList rows;
} Projection;

static double now(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time) != 0) abort();
    return (double)time.tv_sec + (double)time.tv_nsec / 1000000000.0;
}

static bool record(void *opaque, SymbolId a, SymbolId b, SymbolId c) {
    Answers *answers = opaque;
    if (answers->count == answers->capacity) {
        if (answers->capacity > SIZE_MAX / 2u / sizeof *answers->values) return false;
        size_t capacity = answers->capacity ? 2u * answers->capacity : 64u;
        Answer *grown = realloc(answers->values, capacity * sizeof *grown);
        if (!grown) return false;
        answers->values = grown;
        answers->capacity = capacity;
    }
    answers->values[answers->count++] = (Answer){{a,b,c}};
    return true;
}

static int answer_order(const void *p, const void *q) {
    const Answer *left = p, *right = q;
    for (unsigned i = 0; i < 3; ++i) {
        if (left->value[i] != right->value[i])
            return left->value[i] < right->value[i] ? -1 : 1;
    }
    return 0;
}

static void check_answers(Answers *actual, Answers *expected) {
    assert(actual->count == expected->count);
    if (!actual->count) return;
    qsort(actual->values, actual->count, sizeof *actual->values, answer_order);
    qsort(expected->values, expected->count, sizeof *expected->values, answer_order);
    for (size_t i = 0; i < actual->count; ++i)
        assert(!answer_order(&actual->values[i], &expected->values[i]));
}

static uint16_t constructor(const char *name) {
    size_t count;
    const TbConstructor *constructors = dl_constructors(&count);
    for (size_t i = 0; i < count; ++i)
        if (!strcmp(constructors[i].name, name)) return constructors[i].tag;
    abort();
}

static bool collect_projection(void *opaque, CettaIndex occurrence, SymbolId x, SymbolId y) {
    (void)occurrence;
    Projection *projection = opaque;
    ResidentProvider *provider = projection->provider;
    if (x > TB_IMM_PAY || y > TB_IMM_PAY) return false;
    TbTerm row = TB_INT(0);
    if (!(projection->mask & 2u))
        row = tb_mk2(&provider->context.S, provider->cell, TB_INT(y), row);
    if (!(projection->mask & 1u))
        row = tb_mk2(&provider->context.S, provider->cell, TB_INT(x), row);
    tb_list_append(&projection->rows, row);
    ++provider->rows;
    return true;
}

static TbTerm tree(ResidentProvider *provider, const TbTerm *rows, size_t count) {
    if (count == 1) return tb_mk1(&provider->context.S, provider->leaf, rows[0]);
    size_t half = count / 2u;
    TbTerm left = tree(provider, rows, half);
    TbTerm right = tree(provider, rows + half, count - half);
    return tb_mk2(&provider->context.S, provider->branch, left, right);
}

static TbTerm fetch(void *opaque, TbTerm access, TbTerm key) {
    ResidentProvider *provider = opaque;
    if (!provider->ok || !TB_IS_INT(access) || TB_INT_VAL(access) >= dl_view_count) {
        provider->ok = false;
        return TB_NONE;
    }
    InputView view = dl_views[TB_INT_VAL(access)];
    assert(view.relation < dl_relation_count && dl_arities[view.relation] == 2);
    Projection projection = {.provider = provider};
    SymbolId fields[2] = {SYMBOL_ID_NONE, SYMBOL_ID_NONE};
    for (unsigned i = 0; i < 2; ++i) {
        if (!view.bound[i]) continue;
        if (!tb_has_tag_arity(&provider->context.S, key, provider->cell, 2u)) {
            provider->ok = false;
            return TB_NONE;
        }
        TbTerm field = tb_kid(&provider->context.S, key, 0u);
        if (!TB_IS_INT(field)) {
            provider->ok = false;
            return TB_NONE;
        }
        fields[i] = TB_INT_VAL(field);
        projection.mask |= 1u << i;
        key = tb_kid(&provider->context.S, key, 1u);
    }
    ++provider->lookups;
    provider->ok = key == TB_INT(0) &&
        rc_resident_scan(&provider->input, provider->heads[view.relation], projection.mask,
                         fields, collect_projection, &projection);
    TbTerm result = provider->ok && projection.rows.len
        ? tree(provider, projection.rows.items, projection.rows.len) : TB_NONE;
    tb_list_free(&projection.rows);
    return result;
}

static Answers compiled(const RcResident *input, const SymbolId *heads, uint64_t *reads, uint64_t *charged) {
    ResidentProvider provider = {.input = *input, .heads = heads, .ok = true};
    dl_init(&provider.context, 256u);
    provider.cell = constructor("DlCell");
    provider.leaf = constructor("DlLeaf");
    provider.branch = constructor("DlBranch");
    provider.context.host_ud = &provider;
    provider.context.rel_dl_fetch = fetch;
    provider.context.S.work_limit = UINT64_MAX;
    assert(dl_output_count == 1 && dl_arities[dl_outputs[0].relation] == 3);
    TbList result = dl_outputs[0].query(&provider.context);
    assert(provider.ok && !provider.context.S.exhausted);
    Answers answers = {0};
    for (uint32_t i = 0; i < result.len; ++i) {
        TbTerm item = result.items[i];
        assert(tb_has_results(&provider.context.S, item, 3));
        SymbolId fields[3];
        for (uint8_t j = 0; j < 3; ++j) {
            TbTerm value = tb_result_field(&provider.context.S, item, 3, j);
            assert(TB_IS_INT(value));
            fields[j] = TB_INT_VAL(value);
        }
        assert(record(&answers, fields[0], fields[1], fields[2]));
    }
    *reads = provider.rows;
    *charged = provider.context.S.work_used;
    tb_list_free(&result);
    dl_free(&provider.context);
    return answers;
}

static Atom *expression(Arena *arena, SymbolId head, Atom *left, Atom *right) {
    Atom *fields[] = {atom_symbol_id(arena, head), left, right};
    return atom_expr(arena, fields, 3u);
}

static void add(Space *space, Arena *arena, SymbolId head, SymbolId a, SymbolId b) {
    Atom *fact = expression(arena, head, atom_symbol_id(arena, a), atom_symbol_id(arena, b));
    AtomId id = term_universe_store_atom_id(space->native.universe, NULL, fact);
    assert(id != CETTA_ATOM_ID_NONE);
    space_add_atom_id(space, id);
}

static Answers ordinary(Space *space, Arena *arena, const SymbolId *heads) {
    ArenaMark mark = arena_mark(arena);
    Atom *vars[3];
    for (unsigned i = 0; i < 3; ++i)
        vars[i] = atom_var_with_spelling(arena, symbol_intern_cstr(g_symbols, "v"), (VarId){i+11u});
    Atom *patterns[] = {expression(arena, heads[RL_R], vars[0], vars[1]),
                        expression(arena, heads[RL_S], vars[1], vars[2]),
                        expression(arena, heads[RL_T], vars[0], vars[2])};
    BindingSet result;
    space_query_conjunction(space, arena, patterns, 3u, NULL, &result);
    Atom *projection = atom_expr(arena, vars, 3u);
    Answers answers = {0};
    for (CettaIndex i = 0; i < result.len; ++i) {
        Atom *row = bindings_apply(&result.items[i], arena, projection);
        assert(row->kind == ATOM_EXPR && row->expr.len == 3u);
        Atom *const *values = row->expr.elems;
        assert(values[0]->kind == ATOM_SYMBOL && values[1]->kind == ATOM_SYMBOL && values[2]->kind == ATOM_SYMBOL);
        assert(record(&answers, values[0]->sym_id, values[1]->sym_id, values[2]->sym_id));
    }
    binding_set_free(&result);
    arena_reset(arena, mark);
    return answers;
}

static bool count_pair(void *opaque, CettaIndex occurrence, SymbolId a, SymbolId b) {
    (void)occurrence;
    (void)a;
    (void)b;
    ++*(size_t *)opaque;
    return true;
}

static SymbolId name(const char *stem, unsigned i) {
    char text[64];
    int bytes = snprintf(text, sizeof text, "%s_%u", stem, i);
    assert(bytes >= 0 && (size_t)bytes < sizeof text);
    return symbol_intern_cstr(g_symbols, text);
}

typedef struct { FILE *file; unsigned relation; } InputDump;

static bool dump_pair(void *opaque, CettaIndex occurrence, SymbolId a, SymbolId b) {
    (void)occurrence;
    InputDump *dump = opaque;
    return fprintf(dump->file, "%u %" PRIu64 " %" PRIu64 "\n",
                   dump->relation, (uint64_t)a, (uint64_t)b) >= 0;
}

static void dump_snapshot(const RcResident *reader, const SymbolId *heads, const Answers *answers,
                          const char *input, const char *expected) {
    FILE *facts = fopen(input,"w"), *output = fopen(expected,"w");
    assert(facts && output);
    uint32_t values = atomic_load_explicit(&g_symbols->entry_len, memory_order_relaxed);
    fprintf(facts,"%" PRIu32,values);
    for (uint32_t i = 0; i < values; ++i) fprintf(facts," %" PRIu32,i);
    putc('\n',facts);
    const unsigned relations[] = {RL_R,RL_S,RL_T};
    const SymbolId fields[2] = {SYMBOL_ID_NONE,SYMBOL_ID_NONE};
    for (size_t i = 0; i < 3; ++i) {
        InputDump dump = {facts, relations[i]};
        assert(rc_resident_scan(reader,heads[relations[i]],0u,fields,dump_pair,&dump));
    }
    for (size_t i = 0; i < answers->count; ++i) {
        const SymbolId *v = answers->values[i].value;
        fprintf(output,"%zu\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                dl_outputs[0].relation,(uint64_t)v[0],(uint64_t)v[1],(uint64_t)v[2]);
    }
    assert(fclose(facts) == 0 && fclose(output) == 0);
}

static void check_complete_cube(TermUniverse *universe, Arena *scratch, const SymbolId *heads) {
    enum { side = 6 };
    Space space;
    space_init_with_universe(&space,universe);
    space.kind = SPACE_KIND_SET;
    SymbolId r = heads[RL_R], s = heads[RL_S], t = heads[RL_T];
    for (unsigned i = 0; i < side; ++i)
        for (unsigned j = 0; j < side; ++j) {
            add(&space,scratch,s,name("cube_b",i),name("cube_c",j));
            add(&space,scratch,t,name("cube_a",i),name("cube_c",j));
        }
    RcResident old;
    assert(rc_resident_open(&space,scratch,&old));
    assert(rc_resident_prepare(&old,s,0u,name("cube_b",0)));
    assert(rc_resident_prepare(&old,t,0u,name("cube_a",0)));
    for (unsigned i = 0; i < side; ++i)
        for (unsigned j = 0; j < side; ++j)
            add(&space,scratch,r,name("cube_a",i),name("cube_b",j));
    RcTriangleWork work;
    RcResident next;
    Answers delta = {0};
    assert(rc_resident_resume_triangle(&old,r,s,t,record,&delta,&next,&work));
    assert(work.anchors == side*side && work.probes == side*side*side &&
           work.candidates == work.probes && work.emitted == work.probes);
    Answers expected = ordinary(&space,scratch,heads);
    check_answers(&delta,&expected);
    free(delta.values);
    free(expected.values);
    space_free(&space);
}

int main(int argc, char **argv) {
    if (argc != 1 && argc != 3) return 2;
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    Arena persistent, scratch;
    arena_init(&persistent);
    arena_init(&scratch);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space space;
    space_init_with_universe(&space, &universe);
    space.kind = SPACE_KIND_SET;

    enum { history = 1024, width = 512 };
    SymbolId *heads = calloc(dl_relation_count, sizeof *heads);
    assert(heads);
    heads[RL_R] = symbol_intern_cstr(&symbols,RL_R_NAME);
    heads[RL_S] = symbol_intern_cstr(&symbols,RL_S_NAME);
    heads[RL_T] = symbol_intern_cstr(&symbols,RL_T_NAME);
    SymbolId r = heads[RL_R], s = heads[RL_S], t = heads[RL_T];
    SymbolId common = name("z", 0), a0 = name("a", history), a1 = name("a", history+1);
    SymbolId b0 = name("b", history), b1 = name("b", history+1);
    for (unsigned i = 0; i < history; ++i) {
        SymbolId a = name("a", i), b = name("b", i);
        add(&space,&scratch,r,a,b);
        add(&space,&scratch,s,b,common);
        add(&space,&scratch,t,a,common);
    }
    for (unsigned i = 0; i < width; ++i) {
        SymbolId z = name("z", i);
        add(&space,&scratch,s,b0,z);
        add(&space,&scratch,t,a1,z);
    }
    add(&space,&scratch,s,b1,common);
    add(&space,&scratch,t,a0,common);
    SymbolId spare = name("z", 1);
    add(&space,&scratch,t,name("a",0),spare);
    add(&space,&scratch,s,name("b",1),spare);
    double start = now();
    RcResident old;
    assert(rc_resident_open(&space, &scratch, &old));
    assert(rc_resident_prepare(&old,r,0u,a0) && rc_resident_prepare(&old,r,1u,b0));
    assert(rc_resident_prepare(&old,s,0u,b1) && rc_resident_prepare(&old,s,1u,common));
    assert(rc_resident_prepare(&old,t,0u,a0) && rc_resident_prepare(&old,t,1u,common));
    double prepared = now() - start;
    uint64_t reads = 0, charged = 0;
    Answers before = ordinary(&space,&scratch,heads);
    Answers first = compiled(&old,heads,&reads,&charged);
    check_answers(&first,&before);
    assert(before.count == history);
    free(first.values);

    add(&space,&scratch,r,a0,b0);
    add(&space,&scratch,r,a1,b1);
    size_t seen = 0;
    const SymbolId keys[2] = {a0,b0};
    assert(!rc_resident_scan(&old,r,3u,keys,count_pair,&seen) && !seen);
    RcResident next;
    RcTriangleWork work;
    Answers delta = {0};
    start = now();
    assert(rc_resident_resume_triangle(&old,r,s,t,record,&delta,&next,&work));
    double delta_time = now() - start;
    assert(work.anchors == 2 && work.projections == 4 && work.candidates == 2 &&
           work.probes == 2 && work.emitted == 2);
    assert(work.first_partner == 1 && work.second_partner == 1);
    Answer expected_new[] = {{{a0,b0,common}}, {{a1,b1,common}}};
    Answers expected_delta = {.values = expected_new, .count = 2};
    check_answers(&delta, &expected_delta);
    assert(record(&before,a0,b0,common) && record(&before,a1,b1,common));
    Answers after = ordinary(&space,&scratch,heads);
    check_answers(&after,&before);
    for (unsigned i = 0; i < 9; ++i) {
        Answers full, native;
        double ordinary_time, compiled_time;
        if (i % 2 == 0) {
            start = now();
            full = ordinary(&space,&scratch,heads);
            ordinary_time = now() - start;
            start = now();
            native = compiled(&next,heads,&reads,&charged);
            compiled_time = now() - start;
        } else {
            start = now();
            native = compiled(&next,heads,&reads,&charged);
            compiled_time = now() - start;
            start = now();
            full = ordinary(&space,&scratch,heads);
            ordinary_time = now() - start;
        }
        check_answers(&full,&after);
        check_answers(&native,&after);
        printf("full %.9f compiled %.9f borrowed %" PRIu64 " answers %zu work %" PRIu64 "\n",
               ordinary_time,compiled_time,reads,after.count,charged);
        free(full.values);
        free(native.values);
    }
    printf("admit %.9f delta %.9f anchors %" PRIu64 " probes %" PRIu64 "\n",
           prepared,delta_time,work.anchors,work.probes);
    for (unsigned i = 0; i < 9; ++i) {
        Answers again = {0};
        RcResident observed;
        start = now();
        assert(rc_resident_resume_triangle(&old,r,s,t,record,&again,&observed,&work));
        double elapsed = now() - start;
        check_answers(&again,&expected_delta);
        assert(observed.revision == next.revision && work.probes == 2);
        printf("resume %.9f\n",elapsed);
        free(again.values);
    }
    if (argc == 3) dump_snapshot(&next,heads,&after,argv[1],argv[2]);

    /* A triple whose three facts arrive together belongs only to its last
     * read in the rule, irrespective of the physical insertion order. */
    SymbolId a2 = name("a", history+2), b2 = name("b", history+2);
    add(&space,&scratch,t,a2,common);
    add(&space,&scratch,r,a2,b2);
    add(&space,&scratch,s,b2,common);
    add(&space,&scratch,s,name("b",0),spare);
    add(&space,&scratch,t,name("a",1),spare);
    RcResident mixed;
    Answers cross = {0};
    assert(rc_resident_resume_triangle(&next,r,s,t,record,&cross,&mixed,&work));
    Answer expected_cross[] = {{{a2,b2,common}},
        {{name("a",0),name("b",0),spare}}, {{name("a",1),name("b",1),spare}}};
    Answers expected_batch = {.values = expected_cross, .count = 3};
    check_answers(&cross,&expected_batch);
    assert(work.anchors == 5 && work.emitted == 3 && work.probes <= work.candidates);
    for (size_t i = 0; i < cross.count; ++i) {
        const SymbolId *value = cross.values[i].value;
        assert(record(&after,value[0],value[1],value[2]));
    }
    Answers full = ordinary(&space,&scratch,heads);
    check_answers(&full,&after);
    free(full.values);
    free(cross.values);

    add(&space,&scratch,r,a0,b0);
    assert(space_length64(&space) == mixed.count);
    RcResident unchanged;
    assert(rc_resident_resume_triangle(&mixed,r,s,t,record,&delta,&unchanged,&work));
    assert(!work.anchors && delta.count == 2);
    assert(space_truncate64(&space, unchanged.count - 1u));
    RcResident rejected;
    assert(!rc_resident_resume_triangle(&unchanged,r,s,t,record,&delta,&rejected,&work) && delta.count == 2);

    Space bag;
    space_init_with_universe(&bag,&universe);
    add(&bag,&scratch,r,a0,b0);
    add(&bag,&scratch,r,a0,b0);
    RcResident duplicates;
    assert(rc_resident_open(&bag,&scratch,&duplicates));
    assert(rc_resident_scan(&duplicates,r,3u,keys,count_pair,&seen) && seen == 2);
    assert(!rc_resident_resume_triangle(&duplicates,r,s,t,record,&delta,&rejected,&work));
    Atom *variable = atom_var_with_spelling(&scratch, symbol_intern_cstr(&symbols,"open"), (VarId){42u});
    Atom *unclosed = expression(&scratch,r,variable,atom_symbol_id(&scratch,b0));
    space_add_atom_id(&bag,term_universe_store_atom_id(&universe,NULL,unclosed));
    assert(!rc_resident_open(&bag,&scratch,&rejected));
    space_free(&bag);
    check_complete_cube(&universe,&scratch,heads);
    puts("batched cross terms, duplicate occurrences, open input and stale prefixes checked");
    puts("complete cube checked 216 probes and 216 explicit results");
    free(after.values);
    free(before.values);
    free(delta.values);
    free(heads);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    symbol_table_free(&symbols);
    return 0;
}
