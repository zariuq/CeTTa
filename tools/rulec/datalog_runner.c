/* Execute the fact-set observation of a generated Datalog paper program.
 * The loader reads the checked scalar dictionary's ordinals. The provider
 * supplies immutable input relations. A checked input conjunction may use
 * CeTTa's matcher as one premise of the compiled clause. */
#define _POSIX_C_SOURCE 200809L
#include "program.h"

#include <ctype.h>
#include <errno.h>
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

typedef struct {
    size_t relation;
    const int64_t *fields;
    size_t column_count;
    const uint64_t *columns;
} MatchRead;

typedef struct {
    size_t read_count;
    const MatchRead *reads;
    size_t input_count;
    const uint32_t *inputs;
    size_t output_count;
    const uint32_t *outputs;
} MatchRegion;

#define DL_WANT_RETAINED_CALLS 1
#include "layout.h"

#if DL_HAS_NATIVE_MATCH
#include "src/space.h"
#include "src/space_match_backend.h"
#include "src/space_path_index.h"

typedef struct {
    Space space;
    SpaceHeadSnapshot snapshot;
    Arena persistent, scratch;
    SymbolTable symbols;
    TermUniverse universe;
    SymbolId heads[sizeof dl_arities / sizeof *dl_arities];
    SymbolId variable_spelling;
} MatchInput;
#endif

typedef struct {
    uint32_t *fields;
    size_t count, capacity;
} Relation;

typedef struct {
    TbTerm key, value;
    size_t ordinal;
} Projection;

typedef struct {
    dl_Ctx kernel;
    TbMap *views;
    uint32_t value_count;
    uint32_t *ranks;
    uint16_t cell, leaf, branch;
#if DL_HAS_NATIVE_MATCH
    MatchInput *input;
    TbMap *regions;
    struct MatchJob *match;
    bool match_failed;
#endif
} Runner;

static bool read_ordinal(char **cursor, uint32_t *ordinal) {
    char *start = *cursor;
    while (isspace((unsigned char)*start)) ++start;
    if (*start < '0' || *start > '9') return false;
    char *end;
    errno = 0;
    unsigned long n = strtoul(start, &end, 10);
    if (errno || n > UINT32_MAX || (*end && !isspace((unsigned char)*end))) return false;
    *cursor = end;
    *ordinal = (uint32_t)n;
    return true;
}

static bool end_of_record(char *cursor) {
    while (isspace((unsigned char)*cursor)) ++cursor;
    return !*cursor;
}

static bool read_domain(Runner *runner, char *line) {
    if (!read_ordinal(&line, &runner->value_count) || runner->value_count >= (1u << 28)) return false;
    if (runner->value_count) {
        runner->ranks = malloc((size_t)runner->value_count * sizeof *runner->ranks);
        if (!runner->ranks) tb_oom();
    }
    for (uint32_t i = 0; i < runner->value_count; ++i)
        if (!read_ordinal(&line, &runner->ranks[i]) || runner->ranks[i] >= runner->value_count)
            return false;
    return end_of_record(line);
}

static bool load_inputs(Runner *runner, const char *path, Relation *relations) {
    FILE *input = fopen(path, "r");
    if (!input) return false;
    char *line = NULL;
    size_t line_capacity = 0;
    bool ok = getline(&line, &line_capacity, input) >= 0 && read_domain(runner, line);
    while (ok && getline(&line, &line_capacity, input) >= 0) {
        char *cursor = line;
        while (isspace((unsigned char)*cursor)) ++cursor;
        if (!*cursor) continue;
        uint32_t id;
        if (!read_ordinal(&cursor, &id) || id >= dl_relation_count) {
            ok = false;
            break;
        }
        Relation *relation = &relations[id];
        size_t width = dl_arities[id];
        if (width && relation->count == relation->capacity) {
            if (relation->capacity > SIZE_MAX / 2u / width / sizeof *relation->fields) tb_oom();
            relation->capacity = relation->capacity ? relation->capacity * 2u : 16u;
            relation->fields = realloc(relation->fields,
                                       relation->capacity * width * sizeof *relation->fields);
            if (!relation->fields) tb_oom();
        }
        for (size_t field = 0; field < width; ++field) {
            uint32_t value;
            if (!read_ordinal(&cursor, &value) || value >= runner->value_count) {
                ok = false;
                break;
            }
            relation->fields[relation->count * width + field] = value;
        }
        if (!ok || !end_of_record(cursor)) {
            ok = false;
            break;
        }
        ++relation->count;
    }
    ok = ok && !ferror(input);
    free(line);
    fclose(input);
    return ok;
}

static uint16_t constructor(const char *name) {
    size_t count;
    const TbConstructor *constructors = dl_constructors(&count);
    for (size_t i = 0; i < count; ++i)
        if (!strcmp(constructors[i].name, name)) return constructors[i].tag;
    abort();
}

#if !DL_HAS_NATIVE_MATCH
static int projection_order(const void *left, const void *right) {
    const Projection *a = left, *b = right;
    if (a->key != b->key) return a->key < b->key ? -1 : 1;
    return (a->ordinal > b->ordinal) - (a->ordinal < b->ordinal);
}
#endif

static TbTerm tree(Runner *runner, const Projection *rows, size_t count) {
    if (count == 1) return tb_mk1(&runner->kernel.S, runner->leaf, rows[0].value);
    size_t middle = count / 2u;
    TbTerm left = tree(runner, rows, middle);
    TbTerm right = tree(runner, rows + middle, count - middle);
    return tb_mk2(&runner->kernel.S, runner->branch, left, right);
}

#if !DL_HAS_NATIVE_MATCH
static void build_view(Runner *runner, const Relation *relation, size_t access) {
    if (!relation->count) return;
    const InputView view = dl_views[access];
    size_t width = dl_arities[view.relation];
    if (relation->count > SIZE_MAX / sizeof(Projection)) tb_oom();
    Projection *rows = malloc(relation->count * sizeof *rows);
    if (!rows) tb_oom();
    for (size_t i = 0; i < relation->count; ++i) {
        Projection projection = {.key = TB_INT(0), .value = TB_INT(0), .ordinal = i};
        for (size_t j = width; j > 0; --j) {
            size_t field = j - 1u;
            TbTerm value = TB_INT(relation->fields[i * width + field]);
            TbTerm *part = view.bound[field] ? &projection.key : &projection.value;
            *part = tb_mk2(&runner->kernel.S, runner->cell, value, *part);
        }
        rows[i] = projection;
    }
    qsort(rows, relation->count, sizeof *rows, projection_order);
    for (size_t start = 0; start < relation->count;) {
        size_t end = start + 1u;
        while (end < relation->count && rows[start].key == rows[end].key) ++end;
        tb_map_put(&runner->views[access], rows[start].key, tree(runner, rows + start, end - start));
        start = end;
    }
    free(rows);
}
#endif

#if DL_HAS_NATIVE_MATCH
static void match_input_free(MatchInput *input) {
    if (!input) return;
    space_head_snapshot_release(&input->snapshot);
    space_free(&input->space);
    term_universe_free(&input->universe);
    arena_free(&input->scratch);
    arena_free(&input->persistent);
    symbol_table_free(&input->symbols);
    g_symbols = NULL;
    free(input);
}

static MatchInput *match_input(const Relation *relations) {
    MatchInput *input = calloc(1u, sizeof *input);
    if (!input) tb_oom();
    symbol_table_init(&input->symbols);
    symbol_table_init_builtins(&input->symbols, &g_builtin_syms);
    g_symbols = &input->symbols;
    input->variable_spelling = symbol_intern_cstr(g_symbols, "arg");
    arena_init(&input->persistent);
    arena_init(&input->scratch);
    term_universe_init(&input->universe);
    term_universe_set_persistent_arena(&input->universe, &input->persistent);
    space_init_with_universe(&input->space, &input->universe);
    input->space.kind = SPACE_KIND_SET;
    for (size_t r = 0; r < dl_relation_count; ++r) {
        char name[3 + 3 * sizeof r];
        snprintf(name, sizeof name, "dl%zu", r);
        input->heads[r] = symbol_intern_cstr(g_symbols, name);
        const Relation *relation = &relations[r];
        size_t width = dl_arities[r];
        if (relation->count > SIZE_MAX / sizeof(AtomId)) tb_oom();
        AtomId *ids = relation->count ? malloc(relation->count * sizeof *ids) : NULL;
        if (relation->count && !ids) tb_oom();
        for (size_t i = 0; i < relation->count; ++i) {
            Arena *a = &input->scratch;
            ArenaMark mark = arena_mark(a);
            Atom *args[UINT8_MAX + 1u];
            args[0] = atom_symbol_id(a, input->heads[r]);
            for (size_t j = 0; j < width; ++j)
                args[j + 1u] = atom_int(a, relation->fields[i * width + j]);
            ids[i] = term_universe_store_atom_id(&input->universe, NULL, atom_expr(a, args, width + 1u));
            arena_reset(a, mark);
            if (ids[i] == CETTA_ATOM_ID_NONE) {
                free(ids);
                match_input_free(input);
                return NULL;
            }
        }
        bool ok = !relation->count || space_add_atom_ids_batch(&input->space, ids, relation->count);
        free(ids);
        if (!ok) {
            match_input_free(input);
            return NULL;
        }
    }
    if (!space_head_snapshot_init(&input->space, &input->snapshot)) {
        match_input_free(input);
        return NULL;
    }
    return input;
}

static VarId match_var(uint32_t slot) { return var_id_from_base((uint64_t)slot + 1u); }

static Atom *match_variable(MatchInput *input, uint32_t slot) {
    return atom_var_with_spelling(&input->scratch, input->variable_spelling, match_var(slot));
}

static Atom *match_pattern(MatchInput *input, MatchRead read) {
    Arena *a = &input->scratch;
    size_t width = dl_arities[read.relation];
    Atom *args[UINT8_MAX + 1u];
    args[0] = atom_symbol_id(a, input->heads[read.relation]);
    for (size_t i = 0; i < width; ++i) {
        int64_t field = read.fields[i];
        args[i + 1u] = field >= 0 ? atom_int(a, field) : match_variable(input, (uint32_t)(-1 - field));
    }
    return atom_expr(a, args, width + 1u);
}

static bool match_seed(Runner *runner, const MatchRegion *region, TbTerm key, Bindings *seed) {
    TbStore *store = &runner->kernel.S;
    for (size_t i = 0; i < region->input_count; ++i) {
        if (!tb_has_tag_arity(store, key, runner->cell, 2u)) return false;
        TbTerm value = tb_kid(store, key, 0u);
        if (!TB_IS_INT(value) || TB_INT_VAL(value) >= runner->value_count ||
            !bindings_add_id(seed, match_var(region->inputs[i]), runner->input->variable_spelling,
                             atom_int(&runner->input->scratch, TB_INT_VAL(value)))) return false;
        key = tb_kid(store, key, 1u);
    }
    return key == TB_INT(0);
}

typedef struct {
    Runner *runner;
    TbSet seen;
    Projection *unique;
    size_t count, capacity;
    bool invalid;
} MatchResults;

typedef struct MatchJob {
    SpaceMatchProjectionCursor *cursor;
    TbMap *cache;
    TbTerm key;
    ArenaMark origin;
    MatchResults results;
} MatchJob;

static void match_results_clear(MatchResults *results) {
    free(results->unique);
    tb_set_free(&results->seen);
    *results = (MatchResults){.runner = results->runner};
}

static bool match_project(Atom *const *values, size_t width, void *data) {
    MatchResults *results = data;
    Runner *runner = results->runner;
    TbTerm tuple = TB_INT(0);
    for (size_t i = width; i-- > 0u;) {
        Atom *value = values[i];
        if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT ||
            value->ground.ival < 0 || (uint64_t)value->ground.ival >= runner->value_count) {
            results->invalid = true;
            return false;
        }
        tuple = tb_mk2(&runner->kernel.S, runner->cell, TB_INT((uint32_t)value->ground.ival), tuple);
    }
    if (!tb_set_add(&results->seen, tuple)) return true;
    if (results->count == results->capacity) {
        if (results->capacity > SIZE_MAX / 2u / sizeof *results->unique) tb_oom();
        results->capacity = results->capacity ? 2u * results->capacity : 16u;
        results->unique = realloc(results->unique, results->capacity * sizeof *results->unique);
        if (!results->unique) tb_oom();
    }
    results->unique[results->count++].value = tuple;
    return true;
}

static bool match_generic(MatchInput *input, Atom **patterns, const MatchRegion *region,
                          const Bindings *seed, MatchResults *results) {
    Arena *a = &input->scratch;
    BindingSet bindings;
    space_match_backend_clear_error();
    space_query_conjunction(&input->space, a, patterns, region->read_count, seed, &bindings);
    bool ok = space_match_backend_last_error_code() == SPACE_MATCH_BACKEND_ERROR_NONE;
    Atom **values = arena_alloc(a, (region->output_count + 1u) * sizeof *values);
    for (CettaIndex i = 0u; ok && i < bindings.len; ++i) {
        if (!tb_work_tick(&results->runner->kernel.S)) {
            ok = false;
            break;
        }
        for (size_t j = 0u; j < region->output_count; ++j)
            values[j] = bindings_apply(&bindings.items[i], a, match_variable(input, region->outputs[j]));
        ok = match_project(values, region->output_count, results);
    }
    binding_set_free(&bindings);
    return ok;
}

static uint64_t match_allowance(const TbStore *store) {
    if (!store->work_limit) return UINT64_MAX;
    return store->work_used < store->work_limit ? store->work_limit - store->work_used : 0u;
}

static void match_charge(TbStore *store, SpaceMatchProjectionStatus status, uint64_t used) {
    if (!store->work_limit) return;
    store->work_used += used;
    if (status == SPACE_MATCH_PROJECTION_PAUSED) (void)tb_work_tick(store);
}

static bool match_snapshot(MatchInput *input, Atom *const *patterns,
                           const MatchRegion *region, const VarId *variables,
                           MatchResults *results) {
    TbStore *store = &results->runner->kernel.S;
    if (store->exhausted) return false;
    uint64_t used = 0u;
    SpaceMatchProjectionStatus status = space_match_projection_run(
        &input->snapshot, patterns, region->read_count, variables, region->output_count,
        match_allowance(store), match_project, results, &used);
    match_charge(store, status, used);
    return status == SPACE_MATCH_PROJECTION_DONE;
}

static TbTerm complete_projection(MatchResults *results, TbMap *cache, TbTerm key) {
    TbTerm value = results->count ? tree(results->runner, results->unique, results->count) : TB_NONE;
    tb_map_put(cache, key, value ? value : TB_MEMO_FAIL);
    return value;
}

static void match_job_clear(Runner *runner) {
    MatchJob *job = runner->match;
    if (!job || !job->cursor) return;
    space_match_projection_free(job->cursor);
    match_results_clear(&job->results);
    arena_reset(&runner->input->scratch, job->origin);
    job->cursor = NULL;
}

static TbTerm match_job_resume(Runner *runner, TbMap *cache, TbTerm key) {
    MatchJob *job = runner->match;
    if (job->cache != cache || job->key != key) {
        runner->match_failed = true;
        return TB_NONE;
    }
    TbStore *store = &runner->kernel.S;
    uint64_t used = 0u;
    SpaceMatchProjectionStatus status = space_match_projection_advance(
        job->cursor, match_allowance(store), match_project, &job->results, &used);
    match_charge(store, status, used);
    if (status == SPACE_MATCH_PROJECTION_PAUSED) return TB_NONE;
    bool complete = status == SPACE_MATCH_PROJECTION_DONE && !job->results.invalid;
    TbTerm value = complete ? complete_projection(&job->results, cache, key) : TB_NONE;
    runner->match_failed |= !complete;
    match_job_clear(runner);
    return value;
}

static TbTerm match_join(Runner *runner, const MatchRegion *region, TbMap *cache, TbTerm key) {
    MatchInput *input = runner->input;
    if (runner->match_failed) return TB_NONE;
    if (runner->match && runner->match->cursor) return match_job_resume(runner, cache, key);
    TbTerm cached = tb_map_get(cache, key);
    if (cached) return cached == TB_MEMO_FAIL ? TB_NONE : cached;
    Arena *a = &input->scratch;
    ArenaMark mark = arena_mark(a);
    Bindings seed;
    bindings_init(&seed);
    MatchResults results = {.runner = runner};
    bool ok = match_seed(runner, region, key, &seed);
    if (ok) {
        SpaceReadToken read_token = input->snapshot.cursor.read;
        bool current = space_read_token_matches_live_space(read_token, &input->space);
        bool indexed = space_head_snapshot_prefix_intact(&input->snapshot);
        Atom **patterns = arena_alloc(a, region->read_count * sizeof *patterns);
        Atom **applied = arena_alloc(a, region->read_count * sizeof *applied);
        for (size_t i = 0; i < region->read_count; ++i) {
            MatchRead read = region->reads[i];
            patterns[i] = match_pattern(input, read);
            applied[i] = bindings_apply_if_vars(&seed, a, patterns[i]);
            if (indexed)
                space_path_index_prepare_projection(&input->space, read.columns, read.column_count);
        }
        VarId *variables = arena_alloc(a, (region->output_count + 1u) * sizeof *variables);
        for (size_t i = 0; i < region->output_count; ++i)
            variables[i] = match_var(region->outputs[i]);
        if (runner->match) {
            SpaceMatchProjectionCursor *cursor = space_match_projection_open(
                &input->snapshot, applied, region->read_count, variables, region->output_count);
            if (cursor) {
                *runner->match = (MatchJob){cursor, cache, key, mark, results};
                bindings_free(&seed);
                return match_job_resume(runner, cache, key);
            }
            ok = false;
        } else {
            ok = match_snapshot(input, applied, region, variables, &results);
            if (!ok && !results.invalid && !runner->kernel.S.exhausted && current &&
                space_read_token_matches_live_space(read_token, &input->space)) {
                match_results_clear(&results);
                ok = match_generic(input, patterns, region, &seed, &results) &&
                     space_read_token_matches_live_space(read_token, &input->space);
            }
        }
    }
    ok = (ok || runner->kernel.S.exhausted) && !results.invalid;
    bool complete = ok && !runner->kernel.S.exhausted;
    TbTerm value = complete ? complete_projection(&results, cache, key) : TB_NONE;
    match_results_clear(&results);
    bindings_free(&seed);
    arena_reset(a, mark);
    runner->match_failed |= !ok;
    return value;
}

static TbTerm match_region(void *opaque, TbTerm access, TbTerm key) {
    Runner *runner = opaque;
    if (!TB_IS_INT(access) || TB_INT_VAL(access) >= dl_match_count) {
        runner->match_failed = true;
        return TB_NONE;
    }
    size_t id = TB_INT_VAL(access);
    return match_join(runner, &dl_matches[id], &runner->regions[id], key);
}
#endif

#if DL_HAS_INPUTS
static TbTerm fetch(void *opaque, TbTerm access, TbTerm key) {
    Runner *runner = opaque;
    if (!TB_IS_INT(access) || TB_INT_VAL(access) >= dl_view_count) return TB_NONE;
#if DL_HAS_NATIVE_MATCH
    size_t id = TB_INT_VAL(access);
    InputView view = dl_views[id];
    int64_t fields[UINT8_MAX];
    uint32_t inputs[UINT8_MAX], outputs[UINT8_MAX];
    size_t ninputs = 0, noutputs = 0;
    for (uint32_t i = 0; i < dl_arities[view.relation]; ++i) {
        fields[i] = -(int64_t)i - 1;
        if (view.bound[i]) inputs[ninputs++] = i;
        else outputs[noutputs++] = i;
    }
    MatchRead read = {.relation = view.relation, .fields = fields};
    MatchRegion region = {1u, &read, ninputs, inputs, noutputs, outputs};
    return match_join(runner, &region, &runner->views[id], key);
#else
    return tb_map_get(&runner->views[TB_INT_VAL(access)], key);
#endif
}
#endif

#if DL_HAS_ORDER
static bool order(void *opaque, TbTerm operator, TbTerm left, TbTerm right) {
    const Runner *runner = opaque;
    if ((operator != TB_INT(0) && operator != TB_INT(1)) ||
        !TB_IS_INT(left) || !TB_IS_INT(right) ||
        TB_INT_VAL(left) >= runner->value_count || TB_INT_VAL(right) >= runner->value_count)
        return false;
    uint32_t a = runner->ranks[TB_INT_VAL(left)], b = runner->ranks[TB_INT_VAL(right)];
    return a < b || (operator == TB_INT(1) && a == b);
}
#endif

static double now(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time) != 0) abort();
    return (double)time.tv_sec + (double)time.tv_nsec / 1000000000.0;
}

static bool read_allowance(const char *text, uint64_t *value) {
    char *end;
    if (!isdigit((unsigned char)text[0])) return false;
    errno = 0;
    unsigned long long parsed = strtoull(text, &end, 10);
    if (*end || errno || parsed > UINT64_MAX) return false;
    *value = parsed;
    return true;
}

#if defined(DL_RETAINED_CALLS)
static int run_slices(Runner *runner, TbList *results, uint64_t allowance, uint64_t quantum) {
    dl_Ctx *ctx = &runner->kernel;
    TbCallRun run = {0};
    uint64_t spent = 0u;
    int status = 0;
    for (size_t i = 0u; i < dl_output_count; ++i) {
        if (!dl_starts[i](ctx, &run)) {
            status = 4;
            break;
        }
        TbCallRunStatus outcome = TB_CALL_RUN_PENDING;
        while (outcome == TB_CALL_RUN_PENDING && spent < allowance) {
            uint64_t remaining = allowance - spent;
            uint64_t slice = quantum < remaining ? quantum : remaining;
            ctx->S.work_used = 0u;
            ctx->S.work_limit = slice;
            ctx->S.exhausted = false;
            outcome = dl_advance(ctx, &run);
            uint64_t used = ctx->S.work_used;
            if (used > slice &&
                (outcome != TB_CALL_RUN_PENDING || !ctx->S.exhausted || used - slice != 1u))
                outcome = TB_CALL_RUN_INVALID;
            spent += used > slice ? slice : used;
#if DL_HAS_NATIVE_MATCH
            if (runner->match_failed) outcome = TB_CALL_RUN_INVALID;
#endif
            if (outcome == TB_CALL_RUN_PENDING && !used) outcome = TB_CALL_RUN_INVALID;
        }
        if (outcome != TB_CALL_RUN_DONE) {
            status = outcome == TB_CALL_RUN_PENDING ? 3 : 4;
            break;
        }
        if (tb_call_run_readback(&run, &results[i]) != TB_CALL_RUN_DONE) {
            status = 4;
            break;
        }
    }
    tb_call_run_free(&run);
    ctx->S.work_used = status == 3 && spent && spent != UINT64_MAX ? spent + 1u : spent;
    return status;
}
#endif

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    uint64_t allowance = UINT64_MAX, quantum = 0u;
    int pos = 2;
    if (pos < argc && strcmp(argv[pos], "--quantum") != 0 &&
        !read_allowance(argv[pos++], &allowance)) return 2;
    if (pos < argc) {
        if (argc - pos != 2 || strcmp(argv[pos], "--quantum") ||
            !read_allowance(argv[pos + 1], &quantum) || !quantum) return 2;
#if !defined(DL_RETAINED_CALLS)
        fputs("retained calls unavailable for this program\n", stderr);
        return 4;
#endif
    }
    Relation *relations = calloc(dl_relation_count ? dl_relation_count : 1u, sizeof *relations);
    Runner runner = {0};
    runner.views = calloc(dl_view_count ? dl_view_count : 1u, sizeof *runner.views);
    TbList *results = calloc(dl_output_count ? dl_output_count : 1u, sizeof *results);
    if (!relations || !runner.views || !results) tb_oom();
    double start = now();
    dl_init(&runner.kernel, 256u);
    int status = 0;
    if (!load_inputs(&runner, argv[1], relations)) {
        fputs("invalid ordinal input\n", stderr);
        status = 2;
        goto done;
    }
    bool need_cells = false;
    for (size_t i = 0; i < dl_view_count; ++i)
        need_cells |= dl_arities[dl_views[i].relation] != 0u;
#if DL_HAS_NATIVE_MATCH
    runner.input = match_input(relations);
    if (!runner.input) {
        fputs("native input unavailable\n", stderr);
        status = 4;
        goto done;
    }
    runner.regions = calloc(dl_match_count, sizeof *runner.regions);
    if (!runner.regions) tb_oom();
    if (quantum) {
        runner.match = calloc(1u, sizeof *runner.match);
        if (!runner.match) tb_oom();
    }
    for (size_t i = 0; i < dl_match_count; ++i)
        need_cells |= dl_matches[i].input_count || dl_matches[i].output_count;
    runner.kernel.rel_dl_match = match_region;
#endif
    if (need_cells) runner.cell = constructor("DlCell");
    if (dl_view_count || DL_HAS_NATIVE_MATCH) {
        runner.leaf = constructor("DlLeaf");
        runner.branch = constructor("DlBranch");
#if !DL_HAS_NATIVE_MATCH
        for (size_t i = 0; i < dl_view_count; ++i)
            build_view(&runner, &relations[dl_views[i].relation], i);
#endif
    }
    runner.kernel.host_ud = &runner;
#if DL_HAS_NATIVE_MATCH && defined(DL_RETAINED_CALLS)
    dl_bind_read_dl_match(&runner.kernel, tb_pinned_read_stamp);
#endif
#if DL_HAS_INPUTS
    runner.kernel.rel_dl_fetch = fetch;
#if defined(DL_RETAINED_CALLS)
    dl_bind_read_dl_fetch(&runner.kernel, tb_pinned_read_stamp);
#endif
#endif
#if DL_HAS_ORDER
    runner.kernel.rel_dl_order = order;
#if defined(DL_RETAINED_CALLS)
    dl_bind_read_dl_order(&runner.kernel, tb_pinned_read_stamp);
#endif
#endif
    double loaded = now();
#if defined(DL_RETAINED_CALLS)
    if (quantum) status = run_slices(&runner, results, allowance, quantum);
    else
#endif
    {
        runner.kernel.S.work_limit = allowance;
        for (size_t i = 0; i < dl_output_count; ++i) {
            if (allowance == 0 || runner.kernel.S.exhausted) {
                status = 3;
                break;
            }
            results[i] = dl_outputs[i].query(&runner.kernel);
        }
        if (runner.kernel.S.exhausted) status = 3;
    }
    double evaluated = now();
#if DL_HAS_NATIVE_MATCH
    if (runner.match_failed) {
        fputs("native conjunction unavailable\n", stderr);
        status = 4;
        goto done;
    }
#endif
    if (status == 4) {
        fputs("retained call unavailable\n", stderr);
        goto done;
    }
    if (!status) {
        for (size_t i = 0; i < dl_output_count; ++i) {
            size_t relation = dl_outputs[i].relation;
            uint8_t width = dl_arities[relation];
            for (uint32_t j = 0; j < results[i].len; ++j) {
                TbTerm item = results[i].items[j];
                printf("%zu", relation);
                if (width > 1 && !tb_has_results(&runner.kernel.S, item, width)) abort();
                for (uint8_t k = 0; k < width; ++k) {
                    TbTerm value = width == 1 ? item : tb_result_field(&runner.kernel.S, item, width, k);
                    if (!TB_IS_INT(value) || TB_INT_VAL(value) >= runner.value_count) abort();
                    printf("\t%" PRIu32, TB_INT_VAL(value));
                }
                putchar('\n');
            }
        }
    }
    fprintf(stderr, "%s %.9f %.9f %" PRIu64 "\n", status ? "pending" : "complete",
            loaded - start, evaluated - loaded, runner.kernel.S.work_used);
done:
#if DL_HAS_NATIVE_MATCH
    match_job_clear(&runner);
    free(runner.match);
    if (runner.regions)
        for (size_t i = 0; i < dl_match_count; ++i) tb_map_free(&runner.regions[i]);
    free(runner.regions);
    match_input_free(runner.input);
#endif
    for (size_t i = 0; i < dl_relation_count; ++i) free(relations[i].fields);
    for (size_t i = 0; i < dl_view_count; ++i) tb_map_free(&runner.views[i]);
    for (size_t i = 0; i < dl_output_count; ++i) tb_list_free(&results[i]);
    dl_free(&runner.kernel);
    free(relations);
    free(runner.views);
    free(runner.ranks);
    free(results);
    return status;
}
