/* Optional ATP host. XGBoost can rank a batch but has no handle on the proof store.
 * The embedding, callback and model belong to this session only. */
#define _POSIX_C_SOURCE 200809L
#include "cetta_embed.h"
#include <dlfcn.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* XGBoost's stable C API uses uint64_t for bst_ulong. Only dense scalar
 * prediction is needed. No XGBoost headers or link dependency in CeTTa. */
typedef struct {
    void *lib, *booster;
    const char *(*error)(void);
    int (*create)(void *const *, uint64_t, void **);
    int (*load)(void *, const char *);
    int (*param)(void *, const char *, const char *);
    int (*attribute)(void *, const char *, const char **, int *);
    int (*features)(void *, uint64_t *);
    int (*predict)(void *, const char *, const char *, void *,
                   const uint64_t **, uint64_t *, const float **);
    int (*destroy)(void *);
    uint64_t width, batches, rows;
    size_t dense, bags, buckets, capacity;
    float *matrix;
} Ranker;

/* Read an unsigned decimal field, with neither sign nor whitespace.
 * The value must fit within this model's actual row width. */
static int field(const char **at, size_t width, size_t *out) {
    size_t n = 0;
    while (**at >= '0' && **at <= '9') {
        unsigned digit = (unsigned)(*(*at)++ - '0');
        if (n > width / 10u || (n == width / 10u && digit > width % 10u)) return 0;
        n = n * 10u + digit;
    }
    *out = n;
    return n > 0;
}

static int load(Ranker *r, const char *library, const char *model) {
    r->lib = dlopen(library, RTLD_NOW | RTLD_LOCAL);
    if (!r->lib) { fprintf(stderr, "%s\n", dlerror()); return 0; }
#define LOAD(field, name) do { \
    r->field = dlsym(r->lib, name); \
    if (!r->field) { fprintf(stderr, "missing %s\n", name); return 0; } \
} while (0)
    LOAD(error, "XGBGetLastError");
    LOAD(create, "XGBoosterCreate");
    LOAD(load, "XGBoosterLoadModel");
    LOAD(param, "XGBoosterSetParam");
    LOAD(attribute, "XGBoosterGetAttr");
    LOAD(features, "XGBoosterGetNumFeature");
    LOAD(predict, "XGBoosterPredictFromDense");
    LOAD(destroy, "XGBoosterFree");
#undef LOAD
    if (r->create(NULL, 0, &r->booster) || r->load(r->booster, model) ||
        r->param(r->booster, "nthread", "1") || r->features(r->booster, &r->width)) {
        fprintf(stderr, "%s\n", r->error());
        return 0;
    }
    if (!r->width || r->width > SIZE_MAX / sizeof(float)) return 0;
    r->dense = (size_t)r->width;
    int set = 0;
    const char *layout = NULL;
    if (r->attribute(r->booster, "cetta_layout", &layout, &set)) return 0;
    if (set) {
        if (!layout || !field(&layout, r->width, &r->dense) || *layout++ != '+' ||
            !field(&layout, r->width, &r->bags) || *layout || r->dense >= r->width ||
            (r->width - r->dense) % r->bags) {
            fprintf(stderr, "invalid cetta_layout for model width %" PRIu64 "\n", r->width);
            return 0;
        }
        r->buckets = (r->width - r->dense) / r->bags;
    }
    return 1;
}

static int integer_at(const cetta_atom_t *xs, size_t i, int64_t *value) {
    cetta_atom_t *v = NULL;
    if (cetta_embed_atom_child(xs, i, &v) != CETTA_OK) return 0;
    int ok = cetta_embed_atom_get_integer(v, value) == CETTA_OK;
    cetta_embed_atom_release(v);
    return ok;
}

static int scalar(const cetta_atom_t *xs, size_t i, float *value) {
    cetta_atom_t *v = NULL;
    if (cetta_embed_atom_child(xs, i, &v) != CETTA_OK) return 0;
    int64_t integer;
    double x;
    int ok = 1;
    if (cetta_embed_atom_get_integer(v, &integer) == CETTA_OK) *value = (float)integer;
    else if (cetta_embed_atom_get_float(v, &x) == CETTA_OK && isfinite(x) && fabs(x) <= FLT_MAX)
        *value = (float)x;
    else ok = 0;
    cetta_embed_atom_release(v);
    return ok;
}

/* A row is (id (numbers ...) (bag ...) ...). Each bag occupies its own
 * equal-width block of hashed counts. Untagged models take dense data. */
static int encode(const Ranker *r, const cetta_atom_t *batch, size_t i, float *dst) {
    cetta_atom_t *row = NULL, *xs = NULL;
    int64_t id;
    int valid = 0;
    if (cetta_embed_atom_child(batch, i, &row) != CETTA_OK ||
        cetta_embed_atom_arity(row) != r->bags + 2 ||
        !integer_at(row, 0, &id) || id < 0 ||
        cetta_embed_atom_child(row, 1, &xs) != CETTA_OK ||
        cetta_embed_atom_arity(xs) != r->dense) goto done;
    for (size_t j = 0; j < r->dense; ++j)
        if (!scalar(xs, j, &dst[j])) goto done;
    dst += r->dense;
    for (size_t k = 0; k < r->bags; ++k) {
        cetta_embed_atom_release(xs);
        xs = NULL;
        if (cetta_embed_atom_child(row, 2 + k, &xs) != CETTA_OK ||
            cetta_embed_atom_kind(xs) != CETTA_ATOM_EXPRESSION) goto done;
        memset(dst, 0, r->buckets * sizeof *dst);
        size_t count = cetta_embed_atom_arity(xs);
        for (size_t j = 0; j < count; ++j) {
            int64_t feature;
            if (!integer_at(xs, j, &feature) || feature < 0) goto done;
            dst[(uint64_t)feature % r->buckets] += 1.0f;
        }
        dst += r->buckets;
    }
    valid = 1;
done:
    if (xs) cetta_embed_atom_release(xs);
    if (row) cetta_embed_atom_release(row);
    return valid;
}

/* XGBoost owns the scores until the next API call. Copy every scalar
 * into an embedding atom before handing control back to the program. */
static cetta_status_t scores_out(cetta_engine_t *engine, const cetta_atom_t *batch,
                                 const float *scores, size_t n, cetta_atom_t **out) {
    cetta_atom_t **pairs = calloc(n, sizeof *pairs);
    if (!pairs) return CETTA_OUT_OF_MEMORY;
    cetta_status_t status = CETTA_OK;
    for (size_t i = 0; status == CETTA_OK && i < n; ++i) {
        cetta_atom_t *row = NULL, *fields[2] = {NULL, NULL};
        status = cetta_embed_atom_child(batch, i, &row);
        if (status == CETTA_OK) status = cetta_embed_atom_child(row, 0, &fields[0]);
        if (status == CETTA_OK) status = cetta_embed_atom_float(engine, scores[i], &fields[1]);
        if (status == CETTA_OK) status = cetta_embed_atom_expression(engine, fields, 2, &pairs[i]);
        if (fields[0]) cetta_embed_atom_release(fields[0]);
        if (fields[1]) cetta_embed_atom_release(fields[1]);
        if (row) cetta_embed_atom_release(row);
    }
    if (status == CETTA_OK) status = cetta_embed_atom_expression(engine, pairs, n, out);
    for (size_t i = 0; i < n && pairs[i]; ++i) cetta_embed_atom_release(pairs[i]);
    free(pairs);
    return status;
}

static cetta_status_t predict(Ranker *r, cetta_engine_t *engine, const cetta_atom_t *batch,
                              cetta_atom_t **out) {
    size_t n = cetta_embed_atom_arity(batch);
    if (!n || r->width > SIZE_MAX / sizeof(float) / n) goto invalid;
    if (n > r->capacity) {
        float *matrix = realloc(r->matrix, n * r->width * sizeof *matrix);
        if (!matrix) return CETTA_OUT_OF_MEMORY;
        r->matrix = matrix;
        r->capacity = n;
    }
    for (size_t i = 0; i < n; ++i)
        if (!encode(r, batch, i, r->matrix + i * r->width)) goto invalid;
    const uint16_t one = 1;
    char data[192];
    int written = snprintf(data, sizeof data,
        "{\"data\":[%" PRIuPTR ",false],\"shape\":[%zu,%" PRIu64 "],"
        "\"typestr\":\"%cf4\",\"version\":3}", (uintptr_t)r->matrix, n, r->width,
        *(const unsigned char *)&one ? '<' : '>');
    if (written < 0 || (size_t)written >= sizeof data) goto invalid;
    const char *config = "{\"type\":0,\"training\":false,\"iteration_begin\":0,"
        "\"iteration_end\":0,\"missing\":NaN,\"strict_shape\":true,\"cache_id\":0}";
    const uint64_t *shape = NULL;
    const float *scores = NULL;
    uint64_t dim = 0;
    if (r->predict(r->booster, data, config, NULL, &shape, &dim, &scores)) {
        fprintf(stderr, "%s\n", r->error());
        goto invalid;
    }
    if (!scores || !shape || dim != 2 || shape[0] != n || shape[1] != 1) goto invalid;
    for (size_t i = 0; i < n; ++i)
        if (!isfinite(scores[i])) goto invalid;
    ++r->batches;
    r->rows += n;
    return scores_out(engine, batch, scores, n, out);
invalid:
    return cetta_embed_atom_expression(engine, NULL, 0, out);
}

typedef struct {
    Ranker *ranker;
    cetta_engine_t *engine;
    const cetta_atom_t *batch;
} Call;

static cetta_status_t start(void *ctx, cetta_engine_t *engine, cetta_atom_t *const *args,
                            size_t arity, void **cursor) {
    if (arity != 1) return CETTA_INVALID_ARGUMENT;
    Call *call = malloc(sizeof *call);
    if (!call) return CETTA_OUT_OF_MEMORY;
    *call = (Call){ctx, engine, args[0]};
    *cursor = call;
    return CETTA_OK;
}

static cetta_status_t next(void *cursor, cetta_callback_state_t *state, cetta_atom_t **out) {
    Call *call = cursor;
    if (!call->batch) { *state = CETTA_CALLBACK_COMPLETE; return CETTA_OK; }
    cetta_status_t status = predict(call->ranker, call->engine, call->batch, out);
    call->batch = NULL;
    *state = CETTA_CALLBACK_VALUE;
    return status;
}

static void finish(void *cursor, cetta_callback_close_mode_t mode) {
    (void)mode;
    free(cursor);
}

static int show(cetta_result_t *result) {
    for (size_t i = 0; i < cetta_embed_result_count(result); ++i) {
        cetta_atom_t *atom = NULL;
        if (cetta_embed_result_get(result, i, &atom) != CETTA_OK) return 0;
        size_t n = 0;
        cetta_embed_atom_format(atom, NULL, 0, &n);
        char *buf = n ? malloc(n) : NULL;
        int ok = buf && cetta_embed_atom_format(atom, buf, n, &n) == CETTA_OK;
        if (ok) puts(buf);
        free(buf);
        cetta_embed_atom_release(atom);
        if (!ok) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: %s he|he-dtt|petta|petta-extended LIBXGBOOST MODEL PROGRAM.metta [DIRECTIVE ...]\n", argv[0]);
        return 2;
    }
    Ranker ranker = {0};
    int dtt = !strcmp(argv[1], "he-dtt");
    int extended = !strcmp(argv[1], "petta-extended");
    cetta_engine_config_t config = {.size = sizeof config, .abi_version = CETTA_EMBED_ABI_VERSION,
        .language = dtt ? "he" : extended ? "petta" : argv[1],
        .profile = dtt ? "he-dtt" : extended ? "extended" : NULL, .resource_root = "."};
    cetta_engine_t *engine = NULL;
    cetta_atom_t *callback = NULL;
    cetta_result_t *result = NULL;
    int rc = 1;
    if (!load(&ranker, argv[2], argv[3])) goto done;
    cetta_status_t status = cetta_embed_engine_new(&config, &engine);
    cetta_callback_descriptor_t spec = {.size = sizeof spec, .arity = 1,
        .kind = CETTA_CALLBACK_SINGLE, .context = &ranker, .open = start, .next = next, .close = finish};
    if (status == CETTA_OK)
        status = cetta_embed_register_callback(engine, "guide:predict", &spec, &callback);
    if (status == CETTA_OK)
        status = cetta_embed_load(engine, argv[4], NULL, &result);
    for (int i = 5; status == CETTA_OK && result && i < argc; ++i) {
        if (!show(result)) goto done;
        cetta_embed_result_release(result);
        result = NULL;
        struct timespec start, end;
        if (clock_gettime(CLOCK_MONOTONIC, &start)) goto done;
        status = cetta_embed_run(engine, argv[i], strlen(argv[i]), NULL, &result);
        if (clock_gettime(CLOCK_MONOTONIC, &end)) goto done;
        printf("elapsed_us %.3f\n", (end.tv_sec - start.tv_sec) * 1e6 +
               (end.tv_nsec - start.tv_nsec) / 1e3);
    }
    if (status == CETTA_OK && result && show(result)) {
        printf("predicted %" PRIu64 " batches, %" PRIu64 " rows\n", ranker.batches, ranker.rows);
        rc = 0;
    } else {
        cetta_diagnostic_t d = {.size = sizeof d};
        if (result) cetta_embed_result_diagnostic(result, &d);
        fprintf(stderr, "CeTTa status %d %s\n", status, d.message);
    }
done:
    if (result) cetta_embed_result_release(result);
    if (callback) cetta_embed_atom_release(callback);
    if (engine) {
        cetta_embed_engine_close(engine);
        cetta_embed_engine_release(engine);
    }
    free(ranker.matrix);
    if (ranker.booster) ranker.destroy(ranker.booster);
    if (ranker.lib) dlclose(ranker.lib);
    return rc;
}
