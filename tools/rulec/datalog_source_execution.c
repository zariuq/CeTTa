/* Host port for a RuleC image built from a checked Datalog program. */
#define _POSIX_C_SOURCE 200809L
#include "native/source_execution_provider_v2.h"
#include "program.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>

typedef struct {
    const char *name;
    size_t width;
    const uint8_t *types;
} Relation;

typedef struct {
    uint8_t type;
    CettaSourceScalarV1 scalar;
    uint32_t code, rank;
} Value;

typedef struct {
    size_t relation;
    const bool *bound;
    const uint8_t *output_types;
} Access;

typedef struct {
    size_t relation;
    const int64_t *fields;
    const uint64_t *columns;
    size_t column_count;
} Pattern;

typedef struct {
    const Pattern *patterns;
    size_t count;
    const uint32_t *inputs, *outputs;
    size_t input_count, output_count;
    const uint8_t *output_types;
} Region;

typedef struct {
    size_t relation;
    bool (*start)(dl_Ctx *, TbCallRun *);
} Output;

#include "port_layout.h"

enum { MAX_READS = 8, MAX_FIELDS = 64 };
enum { CHECKPOINT_READ_LIMIT = 4096, CHECKPOINT_BYTES = 8 * 1024 * 1024 };

typedef struct {
    size_t read;
    uint32_t key_count, row_count, next;
    uint32_t *scalars;
    uint64_t *occurrences;
} SavedProjection;

/* Numeric scalar codes are private to this immutable dictionary and its
 * append extensions. A fork keeps existing codes and recomputes ranks. */
typedef struct {
    _Atomic size_t references;
    CettaSourcePrefixV2 prefix;
    Value *ordered;
    char *strings;
    size_t value_count, bytes;
    TbMap directory;
    SavedProjection *reads;
    uint32_t read_count, read_capacity;
} Checkpoint;

typedef struct {
    pthread_mutex_t lock;
    Checkpoint *completed;
} Session;

typedef struct {
    TbTerm tuple;
    uint64_t occurrences[MAX_READS];
} Witness;

typedef struct {
    void *cursor;
    TbMap *cache;
    TbTerm key;
    const uint8_t *types;
    size_t width;
    TbSet seen;
    TbList rows;
    TbMap witness_rows;
    Witness *witnesses;
    size_t witness_capacity;
    const SavedProjection *previous;
    uint32_t replayed;
    size_t read, read_count, key_count;
    uint32_t key_codes[MAX_FIELDS];
    bool record;
} Projection;

typedef struct {
    dl_Ctx kernel;
    TbCallRun call;
    const CettaSourceInputPortV1 *input;
    const CettaSourceInputPortV2 *resumable;
    void *capture;
    Session *session;
    Checkpoint *previous, *checkpoint;
    Value *values, *ordered;
    size_t value_count, value_capacity;
    TbMap *inputs, *regions;
    TbList *results;
    Projection projection;
    size_t output;
    uint16_t cell, leaf, branch;
    bool failed;
} Run;

static void release_checkpoint(Checkpoint *checkpoint) {
    if (!checkpoint ||
        atomic_fetch_sub_explicit(&checkpoint->references, 1u, memory_order_acq_rel) != 1u)
        return;
    for (uint32_t i = 0u; i < checkpoint->read_count; ++i) {
        free(checkpoint->reads[i].scalars);
        free(checkpoint->reads[i].occurrences);
    }
    tb_map_free(&checkpoint->directory);
    free(checkpoint->reads);
    free(checkpoint->ordered);
    free(checkpoint->strings);
    free(checkpoint);
}

static void *create_session(void) {
    Session *session = calloc(1u, sizeof(*session));
    if (!session) return NULL;
    if (pthread_mutex_init(&session->lock, NULL) == 0) return session;
    free(session);
    return NULL;
}

static void close_session(void *raw) {
    Session *session = raw;
    release_checkpoint(session->completed);
    pthread_mutex_destroy(&session->lock);
    free(session);
}

static Checkpoint *previous_checkpoint(Session *session, CettaSourcePrefixV2 prefix) {
    pthread_mutex_lock(&session->lock);
    Checkpoint *checkpoint = session->completed;
    if (checkpoint && checkpoint->prefix.instance_id == prefix.instance_id &&
        checkpoint->prefix.prefix_epoch == prefix.prefix_epoch &&
        checkpoint->prefix.ceiling <= prefix.ceiling &&
        atomic_load_explicit(&checkpoint->references, memory_order_relaxed) < SIZE_MAX)
        atomic_fetch_add_explicit(&checkpoint->references, 1u, memory_order_relaxed);
    else checkpoint = NULL;
    pthread_mutex_unlock(&session->lock);
    return checkpoint;
}

static TbTerm projection_hash(size_t read, const uint32_t *key, size_t count) {
    uint32_t hash = tb_mix32((uint32_t)read) ^ tb_mix32((uint32_t)count);
    for (size_t i = 0u; i < count; ++i) hash = tb_mix32(hash ^ key[i]);
    return TB_INT(hash);
}

static const SavedProjection *saved_projection(const Checkpoint *checkpoint,
    size_t read, const uint32_t *key, size_t count) {
    if (!checkpoint) return NULL;
    TbTerm index = tb_map_get(&checkpoint->directory, projection_hash(read, key, count));
    while (index) {
        const SavedProjection *saved = &checkpoint->reads[index - 1u];
        if (saved->read == read && saved->key_count == count &&
            (!count || !memcmp(saved->scalars, key, count * sizeof(*key))))
            return saved;
        index = saved->next;
    }
    return NULL;
}

static int compare_values(const void *left, const void *right) {
    const Value *a = left, *b = right;
    if (a->type != b->type) return a->type < b->type ? -1 : 1;
    if (a->type == 0u) {
        size_t length = a->scalar.length < b->scalar.length ? a->scalar.length : b->scalar.length;
        int cmp = length ? memcmp(a->scalar.bytes, b->scalar.bytes, length) : 0;
        if (cmp) return cmp;
        return (a->scalar.length > b->scalar.length) - (a->scalar.length < b->scalar.length);
    }
    return (a->scalar.integer > b->scalar.integer) - (a->scalar.integer < b->scalar.integer);
}

static bool fits(uint8_t type, CettaSourceScalarV1 scalar) {
    if (type == 0u) return scalar.kind == CETTA_SOURCE_STRING_V1;
    return scalar.kind == CETTA_SOURCE_INTEGER_V1 &&
        (type == 1u || (type == 2u && scalar.integer >= 0));
}

static void add_value(Run *run, Value value) {
    if (run->value_count == run->value_capacity) {
        if (run->value_capacity > SIZE_MAX / 2u / sizeof(*run->ordered)) tb_oom();
        run->value_capacity = run->value_capacity ? run->value_capacity * 2u : 32u;
        run->ordered = realloc(run->ordered, run->value_capacity * sizeof(*run->ordered));
        if (!run->ordered) tb_oom();
    }
    run->ordered[run->value_count++] = value;
}

static bool capture_fact(void *data, size_t index, const CettaSourceScalarV1 *values, size_t width) {
    Run *run = data;
    const Relation *relation = &relations[input_relations[index]];
    if (width != relation->width) return false;
    for (size_t i = 0u; i < width; ++i) {
        uint8_t type = relation->types[i];
        if (!fits(type, values[i])) return false;
        add_value(run, (Value){.type = type, .scalar = values[i], .code = UINT32_MAX});
    }
    return true;
}

static bool prepare_values(Run *run) {
    if (run->previous) {
        if (run->resumable->visit_suffix(run->capture, run->previous->prefix, input_heads,
                                        input_count, capture_fact, run)) {
            for (size_t i = 0u; i < run->previous->value_count; ++i)
                add_value(run, run->previous->ordered[i]);
        } else {
            run->value_count = 0u;
            release_checkpoint(run->previous);
            run->previous = NULL;
        }
    }
    if (!run->previous) {
        for (size_t i = 0u; i < literal_count; ++i) {
            Value literal = literals[i];
            literal.code = (uint32_t)i;
            add_value(run, literal);
        }
        if (!run->input->visit(run->capture, input_heads, input_count, capture_fact, run))
            return false;
    }
    if (run->value_count) qsort(run->ordered, run->value_count, sizeof(Value), compare_values);
    size_t distinct = 0u;
    for (size_t i = 0u; i < run->value_count; ++i) {
        Value value = run->ordered[i];
        if (!distinct || compare_values(&value, &run->ordered[distinct - 1u]))
            run->ordered[distinct++] = value;
        else if (value.code != UINT32_MAX)
            run->ordered[distinct - 1u].code = value.code;
    }
    if (distinct >= (1u << 28)) return false;
    run->value_count = distinct;
    run->values = distinct ? malloc(distinct * sizeof(*run->values)) : NULL;
    if (distinct && !run->values) tb_oom();
    uint32_t next = (uint32_t)(run->previous ? run->previous->value_count : literal_count);
    for (size_t i = 0u; i < distinct; ++i) {
        Value *value = &run->ordered[i];
        value->rank = (uint32_t)i;
        if (value->code == UINT32_MAX) value->code = next++;
        if (value->code >= distinct) return false;
        run->values[value->code] = *value;
    }
    return true;
}

static uint16_t constructor(const char *name) {
    size_t count;
    const TbConstructor *constructors = dl_constructors(&count);
    for (size_t i = 0u; i < count; ++i)
        if (!strcmp(constructors[i].name, name)) return constructors[i].tag;
    return 0u;
}

static TbTerm member_tree(Run *run, const TbTerm *rows, size_t count) {
    if (!count) return TB_NONE;
    if (count == 1u) return tb_mk1(&run->kernel.S, run->leaf, rows[0]);
    size_t middle = count / 2u;
    TbTerm left = member_tree(run, rows, middle);
    TbTerm right = member_tree(run, rows + middle, count - middle);
    return tb_mk2(&run->kernel.S, run->branch, left, right);
}

static TbTerm encode_binding(Run *run, const CettaSourceScalarV1 *values, size_t width) {
    Projection *projection = &run->projection;
    if (width != projection->width) return TB_NONE;
    TbTerm tuple = TB_INT(0);
    for (size_t i = width; i > 0u; --i) {
        Value key = {.type = projection->types[i - 1u], .scalar = values[i - 1u]};
        if (!fits(key.type, key.scalar)) return TB_NONE;
        const Value *value = bsearch(&key, run->ordered, run->value_count, sizeof(Value), compare_values);
        if (!value) return TB_NONE;
        tuple = tb_mk2(&run->kernel.S, run->cell, TB_INT(value->code), tuple);
    }
    return tuple;
}

static bool add_binding(void *data, const CettaSourceScalarV1 *values, size_t width) {
    Run *run = data;
    TbTerm tuple = encode_binding(run, values, width);
    if (!tuple) return false;
    if (tb_set_add(&run->projection.seen, tuple)) tb_list_append(&run->projection.rows, tuple);
    return true;
}

static int compare_occurrences(const uint64_t *a, const uint64_t *b, size_t count) {
    for (size_t i = 0u; i < count; ++i) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static int compare_witnesses(const void *left, const void *right) {
    const Witness *a = left, *b = right;
    return compare_occurrences(a->occurrences, b->occurrences, MAX_READS);
}

static bool remember_witness(Projection *projection, TbTerm tuple,
                              const uint64_t *occurrences) {
    TbTerm existing = tb_map_get(&projection->witness_rows, tuple);
    if (existing) {
        Witness *first = &projection->witnesses[existing - 1u];
        if (compare_occurrences(occurrences, first->occurrences, projection->read_count) < 0)
            memcpy(first->occurrences, occurrences, projection->read_count * sizeof(*occurrences));
        return true;
    }
    size_t index = projection->rows.len;
    if (index >= UINT32_MAX) return false;
    if (index == projection->witness_capacity) {
        size_t capacity = index ? index * 2u : 16u;
        if (capacity < index || capacity > SIZE_MAX / sizeof(Witness)) return false;
        Witness *witnesses = realloc(projection->witnesses, capacity * sizeof(*witnesses));
        if (!witnesses) return false;
        projection->witnesses = witnesses;
        projection->witness_capacity = capacity;
    }
    Witness *first = &projection->witnesses[index];
    *first = (Witness){.tuple = tuple};
    memcpy(first->occurrences, occurrences, projection->read_count * sizeof(*occurrences));
    tb_map_put(&projection->witness_rows, tuple, (TbTerm)(index + 1u));
    tb_list_append(&projection->rows, tuple);
    return true;
}

static bool add_witness(void *data, const CettaSourceScalarV1 *values, size_t width,
    const uint64_t *occurrences, size_t count) {
    Run *run = data;
    TbTerm tuple = encode_binding(run, values, width);
    return tuple && count == run->projection.read_count &&
        remember_witness(&run->projection, tuple, occurrences);
}

static void close_projection(Run *run) {
    Projection *projection = &run->projection;
    if (projection->cursor) run->input->close(projection->cursor);
    tb_set_free(&projection->seen);
    tb_list_free(&projection->rows);
    tb_map_free(&projection->witness_rows);
    free(projection->witnesses);
    *projection = (Projection){0};
}

static bool read_codes(Run *run, TbTerm key, uint32_t *codes, size_t count);

static void save_projection(Run *run) {
    Checkpoint *checkpoint = run->checkpoint;
    if (!checkpoint || checkpoint->read_count == CHECKPOINT_READ_LIMIT) return;
    const Projection *projection = &run->projection;
    size_t rows = projection->rows.len;
    size_t bytes_per_row = projection->width * sizeof(uint32_t) +
        projection->read_count * sizeof(uint64_t);
    size_t key_bytes = projection->key_count * sizeof(uint32_t);
    size_t remaining = CHECKPOINT_BYTES - checkpoint->bytes;
    if (key_bytes > remaining || rows > (remaining - key_bytes) / bytes_per_row) return;
    size_t code_count = projection->key_count + rows * projection->width;
    size_t occurrence_count = rows * projection->read_count;
    uint32_t *codes = code_count ? malloc(code_count * sizeof(*codes)) : NULL;
    uint64_t *occurrences = occurrence_count ? malloc(occurrence_count * sizeof(*occurrences)) : NULL;
    if ((code_count && !codes) || (occurrence_count && !occurrences)) goto failed;
    if (key_bytes) memcpy(codes, projection->key_codes, key_bytes);
    for (size_t i = 0u; i < rows; ++i) {
        uint32_t *row = projection->width ? codes + projection->key_count + i * projection->width : NULL;
        if (!read_codes(run, projection->rows.items[i], row, projection->width)) goto failed;
        memcpy(occurrences + i * projection->read_count, projection->witnesses[i].occurrences,
            projection->read_count * sizeof(*occurrences));
    }
    if (checkpoint->read_count == checkpoint->read_capacity) {
        uint32_t capacity = checkpoint->read_capacity ? checkpoint->read_capacity * 2u : 16u;
        SavedProjection *reads = realloc(checkpoint->reads, capacity * sizeof(*reads));
        if (!reads) goto failed;
        checkpoint->reads = reads;
        checkpoint->read_capacity = capacity;
    }
    TbTerm hash = projection_hash(projection->read, projection->key_codes, projection->key_count);
    uint32_t next = tb_map_get(&checkpoint->directory, hash);
    checkpoint->reads[checkpoint->read_count++] = (SavedProjection){
        .read = projection->read, .key_count = (uint32_t)projection->key_count,
        .row_count = (uint32_t)rows, .next = next, .scalars = codes, .occurrences = occurrences,
    };
    checkpoint->bytes += key_bytes + rows * bytes_per_row;
    tb_map_put(&checkpoint->directory, hash, checkpoint->read_count);
    return;
failed:
    free(codes);
    free(occurrences);
}

static TbTerm scan_projection(Run *run, TbMap *cache, TbTerm key) {
    Projection *projection = &run->projection;
    if (!projection->cursor || projection->cache != cache || projection->key != key) {
        run->failed = true;
        return TB_NONE;
    }
    TbStore *store = &run->kernel.S;
    const SavedProjection *saved = projection->previous;
    while (saved && projection->replayed < saved->row_count) {
        if (!tb_work_tick(store)) return TB_NONE;
        size_t row = projection->replayed++;
        TbTerm tuple = TB_INT(0);
        for (size_t i = projection->width; i > 0u; --i) {
            uint32_t code = saved->scalars[saved->key_count + row * projection->width + i - 1u];
            tuple = tb_mk2(store, run->cell, TB_INT(code), tuple);
        }
        if (!remember_witness(projection, tuple, saved->occurrences + row * projection->read_count)) {
            run->failed = true;
            return TB_NONE;
        }
    }
    uint64_t budget = store->work_used < store->work_limit ? store->work_limit - store->work_used : 0u;
    uint64_t used = 0u;
    CettaSourceExecutionStatusV1 status = projection->record
        ? run->resumable->advance_witnesses(projection->cursor, budget, add_witness, run, &used)
        : run->input->advance(projection->cursor, budget, add_binding, run, &used);
    if (used > budget || (status == CETTA_SOURCE_PAUSED_V1 && used != budget)) {
        run->failed = true;
        return TB_NONE;
    }
    store->work_used += used;
    if (status == CETTA_SOURCE_PAUSED_V1) {
        (void)tb_work_tick(store);
        return TB_NONE;
    }
    TbTerm tree = TB_NONE;
    if (status == CETTA_SOURCE_DONE_V1) {
        if (saved && projection->rows.len > 1u) {
            qsort(projection->witnesses, projection->rows.len, sizeof(Witness), compare_witnesses);
            for (size_t i = 0u; i < projection->rows.len; ++i)
                projection->rows.items[i] = projection->witnesses[i].tuple;
        }
        if (projection->record) save_projection(run);
        tree = member_tree(run, projection->rows.items, projection->rows.len);
        tb_map_put(cache, key, tree ? tree : TB_MEMO_FAIL);
    } else run->failed = true;
    close_projection(run);
    return tree;
}

static bool read_codes(Run *run, TbTerm key, uint32_t *codes, size_t count) {
    TbStore *store = &run->kernel.S;
    for (size_t i = 0u; i < count; ++i) {
        if (!tb_has_tag_arity(store, key, run->cell, 2u)) return false;
        TbTerm value = tb_kid(store, key, 0u);
        if (!TB_IS_INT(value) || TB_INT_VAL(value) >= run->value_count) return false;
        codes[i] = TB_INT_VAL(value);
        key = tb_kid(store, key, 1u);
    }
    return key == TB_INT(0);
}

TB_FN TbTerm match_region(Run *run, const Region *region, size_t read, TbMap *cache, TbTerm key) {
    if (run->failed) return TB_NONE;
    if (run->projection.cursor) return scan_projection(run, cache, key);
    TbTerm cached = tb_map_get(cache, key);
    if (cached) return cached == TB_MEMO_FAIL ? TB_NONE : cached;

    uint32_t codes[MAX_FIELDS];
    if (region->input_count > sizeof codes / sizeof *codes ||
        !read_codes(run, key, codes, region->input_count)) {
        run->failed = true;
        return TB_NONE;
    }
    CettaSourcePatternV1 patterns[MAX_READS];
    CettaSourceFieldV1 fields[MAX_READS][15];
    if (!region->count || region->count > sizeof patterns / sizeof *patterns) {
        run->failed = true;
        return TB_NONE;
    }
    for (size_t i = 0u; i < region->count; ++i) {
        const Pattern *pattern = &region->patterns[i];
        const Relation *relation = &relations[pattern->relation];
        if (relation->width > sizeof fields[i] / sizeof *fields[i]) {
            run->failed = true;
            return TB_NONE;
        }
        for (size_t j = 0u; j < relation->width; ++j) {
            int64_t term = pattern->fields[j];
            uint32_t code;
            if (term < 0) {
                uint32_t slot = (uint32_t)(-1 - term);
                size_t input = 0u;
                while (input < region->input_count && slot != region->inputs[input]) ++input;
                if (input == region->input_count) {
                    fields[i][j] = (CettaSourceFieldV1){.variable = true, .slot = slot};
                    continue;
                }
                code = codes[input];
            } else code = (uint32_t)term;
            if (code >= run->value_count || run->values[code].type != relation->types[j]) {
                run->failed = true;
                return TB_NONE;
            }
            fields[i][j] = (CettaSourceFieldV1){.literal = run->values[code].scalar};
        }
        patterns[i] = (CettaSourcePatternV1){relation->name, fields[i], relation->width,
            pattern->columns, pattern->column_count};
    }
    const SavedProjection *saved = saved_projection(run->previous, read, codes, region->input_count);
    void *cursor = saved ? run->resumable->open_delta(run->capture, run->previous->prefix,
        patterns, region->count, region->outputs, region->output_count) : NULL;
    if (!cursor) {
        saved = NULL;
        cursor = run->input->open(run->capture, patterns, region->count, region->outputs, region->output_count);
    }
    if (!cursor) {
        run->failed = true;
        return TB_NONE;
    }
    run->projection = (Projection){.cursor = cursor, .cache = cache, .key = key,
        .types = region->output_types, .width = region->output_count, .previous = saved,
        .read = read, .read_count = region->count, .key_count = region->input_count,
        .record = saved || (run->checkpoint && run->checkpoint->read_count < CHECKPOINT_READ_LIMIT &&
            run->checkpoint->bytes < CHECKPOINT_BYTES)};
    memcpy(run->projection.key_codes, codes, region->input_count * sizeof(*codes));
    return scan_projection(run, cache, key);
}

#if PORT_MATCH
static TbTerm match(void *data, TbTerm access, TbTerm key) {
    Run *run = data;
    if (!TB_IS_INT(access) || TB_INT_VAL(access) >= region_count) return TB_NONE;
    size_t id = TB_INT_VAL(access);
    return match_region(run, &regions[id], access_count + id, &run->regions[id], key);
}
#endif

#if PORT_FETCH
static TbTerm fetch(void *data, TbTerm access, TbTerm key) {
    Run *run = data;
    if (!TB_IS_INT(access) || TB_INT_VAL(access) >= access_count) return TB_NONE;
    size_t id = TB_INT_VAL(access);
    const Access *view = &accesses[id];
    size_t width = relations[view->relation].width;
    if (width > 15u) {
        run->failed = true;
        return TB_NONE;
    }
    int64_t fields[15];
    uint32_t inputs[15], outputs[15];
    size_t nin = 0u, nout = 0u;
    for (uint32_t i = 0u; i < width; ++i) {
        fields[i] = -1 - (int64_t)i;
        if (view->bound[i]) inputs[nin++] = i;
        else outputs[nout++] = i;
    }
    Pattern pattern = {.relation = view->relation, .fields = fields};
    Region region = {&pattern, 1u, inputs, outputs, nin, nout, view->output_types};
    return match_region(run, &region, id, &run->inputs[id], key);
}
#endif

#if PORT_ORDER
static bool order(void *data, TbTerm operator, TbTerm left, TbTerm right) {
    const Run *run = data;
    if ((operator != TB_INT(0) && operator != TB_INT(1)) ||
        !TB_IS_INT(left) || !TB_IS_INT(right) ||
        TB_INT_VAL(left) >= run->value_count || TB_INT_VAL(right) >= run->value_count)
        return false;
    const Value *a = &run->values[TB_INT_VAL(left)], *b = &run->values[TB_INT_VAL(right)];
    return a->type == b->type && (a->rank < b->rank || (operator == TB_INT(1) && a->rank == b->rank));
}
#endif

static void close_run(void *data) {
    Run *run = data;
    close_projection(run);
    tb_call_run_free(&run->call);
    if (run->inputs)
        for (size_t i = 0u; i < access_count; ++i) tb_map_free(&run->inputs[i]);
    if (run->regions)
        for (size_t i = 0u; i < region_count; ++i) tb_map_free(&run->regions[i]);
    if (run->results)
        for (size_t i = 0u; i < output_count; ++i) tb_list_free(&run->results[i]);
    free(run->inputs);
    free(run->regions);
    free(run->results);
    free(run->values);
    free(run->ordered);
    release_checkpoint(run->previous);
    release_checkpoint(run->checkpoint);
    dl_free(&run->kernel);
    free(run);
}

static Checkpoint *new_checkpoint(const Run *run, CettaSourcePrefixV2 prefix) {
    if (run->value_count > CHECKPOINT_BYTES / sizeof(Value)) return NULL;
    size_t bytes = run->value_count * sizeof(Value);
    for (size_t i = 0u; i < run->value_count; ++i) {
        const Value *value = &run->ordered[i];
        if (value->type != 0u) continue;
        if (value->scalar.length > CHECKPOINT_BYTES - bytes) return NULL;
        bytes += value->scalar.length;
    }
    Checkpoint *checkpoint = calloc(1u, sizeof(*checkpoint));
    if (!checkpoint) return NULL;
    atomic_init(&checkpoint->references, 1u);
    checkpoint->prefix = prefix;
    checkpoint->bytes = bytes;
    return checkpoint;
}

static void publish_checkpoint(Run *run) {
    Checkpoint *checkpoint = run->checkpoint;
    if (!checkpoint) return;
    size_t count = run->value_count, length = 0u;
    for (size_t i = 0u; i < count; ++i)
        if (run->ordered[i].type == 0u) length += run->ordered[i].scalar.length;
    checkpoint->ordered = count ? malloc(count * sizeof(Value)) : NULL;
    checkpoint->strings = malloc(length ? length : 1u);
    if ((count && !checkpoint->ordered) || !checkpoint->strings) return;
    char *bytes = checkpoint->strings;
    for (size_t i = 0u; i < count; ++i) {
        Value value = run->ordered[i];
        if (value.type == 0u) {
            if (value.scalar.length) memcpy(bytes, value.scalar.bytes, value.scalar.length);
            value.scalar.bytes = bytes;
            bytes += value.scalar.length;
        }
        checkpoint->ordered[i] = value;
    }
    checkpoint->value_count = count;

    Session *session = run->session;
    pthread_mutex_lock(&session->lock);
    Checkpoint *held = session->completed;
    CettaSourcePrefixV2 prefix = checkpoint->prefix;
    if (!held || held->prefix.instance_id != prefix.instance_id ||
        held->prefix.prefix_epoch < prefix.prefix_epoch ||
        (held->prefix.prefix_epoch == prefix.prefix_epoch && held->prefix.ceiling < prefix.ceiling)) {
        session->completed = checkpoint;
        run->checkpoint = NULL;
    } else held = NULL;
    pthread_mutex_unlock(&session->lock);
    release_checkpoint(held);
}

static CettaSourceExecutionStatusV1 start_run(const char *wire, size_t length, const char *separator,
    const CettaSourceInputPortV1 *input, const CettaSourceInputPortV2 *resumable,
    Session *session, void *capture, void **result) {
    if (length != sizeof program_wire - 1u || memcmp(wire, program_wire, length) ||
        strcmp(separator, ":")) return CETTA_SOURCE_DECLINED_V1;
    Run *run = calloc(1u, sizeof(*run));
    if (!run) return CETTA_SOURCE_UNAVAILABLE_V1;
    dl_init(&run->kernel, 256u);
    run->input = input;
    run->capture = capture;
    run->resumable = resumable;
    run->session = session;
    CettaSourcePrefixV2 prefix = {0};
    bool captured = resumable && resumable->prefix(capture, &prefix);
    if (captured) run->previous = previous_checkpoint(session, prefix);
    if (!prepare_values(run)) {
        close_run(run);
        return CETTA_SOURCE_DECLINED_V1;
    }
    if (captured) run->checkpoint = new_checkpoint(run, prefix);
    run->inputs = calloc(access_count ? access_count : 1u, sizeof(TbMap));
    run->regions = calloc(region_count ? region_count : 1u, sizeof(TbMap));
    run->results = calloc(output_count ? output_count : 1u, sizeof(TbList));
    if (!run->inputs || !run->regions || !run->results) {
        close_run(run);
        return CETTA_SOURCE_UNAVAILABLE_V1;
    }
    run->cell = constructor("DlCell");
    run->leaf = constructor("DlLeaf");
    run->branch = constructor("DlBranch");
    run->kernel.host_ud = run;
#if PORT_FETCH
    run->kernel.rel_dl_fetch = fetch;
    dl_bind_read_dl_fetch(&run->kernel, tb_pinned_read_stamp);
#endif
#if PORT_MATCH
    run->kernel.rel_dl_match = match;
    dl_bind_read_dl_match(&run->kernel, tb_pinned_read_stamp);
#endif
#if PORT_ORDER
    run->kernel.rel_dl_order = order;
    dl_bind_read_dl_order(&run->kernel, tb_pinned_read_stamp);
#endif
    *result = run;
    return CETTA_SOURCE_PAUSED_V1;
}

static CettaSourceExecutionStatusV1 start(const char *wire, size_t length, const char *separator,
    const CettaSourceInputPortV1 *input, void *capture, void **result) {
    return start_run(wire, length, separator, input, NULL, NULL, capture, result);
}

static CettaSourceExecutionStatusV1 start_resumable(void *session, const char *wire,
    size_t length, const char *separator, const CettaSourceInputPortV2 *input,
    void *capture, void **result) {
    return start_run(wire, length, separator, input->base, input, session, capture, result);
}

static void json_text(FILE *out, const char *bytes, size_t length) {
    fputc('"', out);
    for (size_t i = 0u; i < length; ++i) {
        unsigned char byte = (unsigned char)bytes[i];
        if (byte == '\\' || byte == '"') fprintf(out, "\\%c", byte);
        else if (byte < 32u) fprintf(out, "\\u%04x", (unsigned)byte);
        else fputc(byte, out);
    }
    fputc('"', out);
}

/* Use the prepared port's structural representation of ground host atoms. */
static bool write_output(FILE *out, const Run *run) {
    bool printed = false;
    for (size_t i = 0u; i < output_count; ++i) {
        const Relation *relation = &relations[outputs[i].relation];
        const TbList *answers = &run->results[i];
        for (uint32_t j = 0u; j < answers->len; ++j) {
            if (printed) fputc(',', out);
            printed = true;
            fputs("{\"expression\":[{\"symbol\":", out);
            json_text(out, relation->name, strlen(relation->name));
            fputc('}', out);
            TbTerm tuple = answers->items[j];
            for (size_t k = 0u; k < relation->width; ++k) {
                TbTerm code = relation->width == 1u ? tuple :
                    tb_result_field(&run->kernel.S, tuple, (uint8_t)relation->width, (uint8_t)k);
                if (!TB_IS_INT(code) || TB_INT_VAL(code) >= run->value_count) return false;
                const Value *value = &run->values[TB_INT_VAL(code)];
                if (value->type != relation->types[k]) return false;
                if (value->type == 0u) {
                    fputs(",{\"string\":", out);
                    json_text(out, value->scalar.bytes, value->scalar.length);
                    fputc('}', out);
                } else fprintf(out, ",{\"integer\":\"%" PRId64 "\"}", value->scalar.integer);
            }
            fputs("]}", out);
        }
    }
    return !ferror(out);
}

static bool render(Run *run, char **reply, size_t *length) {
    FILE *out = open_memstream(reply, length);
    if (!out) return false;
    fputs("{\"status\":\"complete\",\"values\":[", out);
    bool ok = write_output(out, run);
    fputs("],\"publication\":{\"kind\":\"transform\",\"mode\":\"insert-absent\","
          "\"consume\":[],\"additions\":[", out);
    ok = ok && write_output(out, run);
    fputs("]}}", out);
    if (fclose(out) != 0 || !ok) {
        free(*reply);
        *reply = NULL;
        *length = 0u;
        return false;
    }
    return true;
}

static CettaSourceExecutionStatusV1 advance(void *data, uint64_t budget, uint64_t *used,
                                            char **reply, size_t *length) {
    Run *run = data;
    TbStore *store = &run->kernel.S;
    store->work_limit = budget;
    store->work_used = 0u;
    store->exhausted = false;
    for (; run->output < output_count; ++run->output) {
        if (!run->call.root && !outputs[run->output].start(&run->kernel, &run->call))
            return CETTA_SOURCE_UNAVAILABLE_V1;
        TbCallRunStatus status = dl_advance(&run->kernel, &run->call);
        if (run->failed) return CETTA_SOURCE_UNAVAILABLE_V1;
        if (status == TB_CALL_RUN_PENDING) {
            *used = store->work_used;
            if (store->exhausted && *used > budget) --*used;
            return CETTA_SOURCE_PAUSED_V1;
        }
        if (status != TB_CALL_RUN_DONE ||
            tb_call_run_readback(&run->call, &run->results[run->output]) != TB_CALL_RUN_DONE)
            return CETTA_SOURCE_UNAVAILABLE_V1;
        run->call.root = NULL;
    }
    *used = store->work_used;
    if (!render(run, reply, length)) return CETTA_SOURCE_UNAVAILABLE_V1;
    publish_checkpoint(run);
    return CETTA_SOURCE_DONE_V1;
}

static const CettaSourceExecutionV1 execution_provider = {
    1u, "declared-output-fact-set", start, advance, close_run, free,
};

__attribute__((visibility("default")))
const CettaSourceExecutionV1 *cetta_source_execution_v1(void) {
    return &execution_provider;
}

__attribute__((visibility("default")))
const CettaSourceExecutionV2 *cetta_source_execution_v2(void) {
    static const CettaSourceExecutionV2 provider = {
        .abi_version = 2u, .base = &execution_provider, .create_session = create_session,
        .close_session = close_session, .start = start_resumable,
    };
    return &provider;
}
