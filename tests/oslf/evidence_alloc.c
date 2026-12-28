/* Refuse each allocation belonging to order analysis and replay in turn.
 * Keep the reader, explorer and output sinks independent of that fault.
 * Both complete and truncated certificates exercise the cleanup paths. */
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed at %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static atomic_size_t attempts;
static size_t fail_at;
static bool refuse(void) { return atomic_fetch_add(&attempts,1) + 1 == fail_at; }
static void *trial_calloc(size_t count, size_t width) { return refuse() ? NULL : calloc(count, width); }
static void *trial_malloc(size_t width) { return refuse() ? NULL : malloc(width); }
static void *trial_realloc(void *old, size_t size) { return refuse() ? NULL : realloc(old, size); }
static FILE *trial_stream(char **text, size_t *bytes) { return refuse() ? NULL : open_memstream(text, bytes); }

#define calloc trial_calloc
#define malloc trial_malloc
#define realloc trial_realloc
#define open_memstream trial_stream
#include "../../native/oslf/evidence.c"
#undef calloc
#undef malloc
#undef realloc
#undef open_memstream

static char *run_trial(const char *text, const char *proof, size_t bytes, size_t fail,
                       uint32_t workers, FILE *err) {
    char *result = NULL;
    size_t length = 0;
    FILE *sink = open_memstream(&result, &length);
    CHECK(sink);
    attempts = 0;
    fail_at = fail;
    int status = cetta_oslf_transform_run_threads(text, strlen(text), proof, bytes, workers, sink, err);
    fail_at = 0;
    CHECK(!status && length && !fclose(sink));
    CHECK(attempts >= fail);
    return result;
}

static size_t one_at_a_time(const char *text, const char *proof, size_t bytes,
                            const char *ordinary, const char *serial, bool truncated, FILE *err) {
    uint32_t workers = serial ? 2 : 1;
    char *full = run_trial(text, proof, bytes, 0, workers, err);
    size_t allocations = attempts;
    if (truncated) CHECK(!strcmp(full, ordinary));
    for (size_t i = 1; i <= allocations; ++i) {
        char *trial = run_trial(text, proof, bytes, i, workers, err);
        if (strcmp(trial, ordinary) && strcmp(trial, full) &&
            (!serial || truncated || strcmp(trial, serial))) {
            fprintf(stderr, "refusal %zu in a %u-worker run\n%s\n%s\n%s\n", i, workers, text, full, trial);
            exit(1);
        }
        free(trial);
    }
    free(full);
    return allocations;
}

static char *image_for(const char *text, size_t *size, FILE *err) {
    char *image = NULL;
    FILE *out = open_memstream(&image, size);
    CHECK(out && !cetta_oslf_transform_image(text, strlen(text), out, err));
    CHECK(*size > 2 && !fclose(out));
    CHECK(image[*size - 1] == '\n' && image[*size - 2] == '}');
    return image;
}

static size_t exercise(const char *text, FILE *err) {
    size_t bytes = 0;
    char *proof = image_for(text, &bytes, err);
    char *ordinary = run_trial(text, NULL, 0, 0, 1, err);
    char *serial = run_trial(text, proof, bytes, 0, 1, err);
    size_t checked = one_at_a_time(text, proof, bytes, ordinary, NULL, false, err);
    checked += one_at_a_time(text, proof, bytes - 2, ordinary, NULL, true, err);
    checked += one_at_a_time(text, proof, bytes, ordinary, serial, false, err);
    checked += one_at_a_time(text, proof, bytes - 2, ordinary, serial, true, err);
    free(serial);
    free(proof);
    free(ordinary);
    return checked;
}

static void short_outputs(FILE *err) {
    const char *file = "examples/oslf/Quorums.module";
    const char *input = "(step one)(transform tick (take (queued $x)) (make (done $x))) (queued a)";
    size_t len = strlen(input), bytes = 0, count = 0;
    char *proof = image_for(input, &bytes, err);
    char *quorum = NULL;
    FILE *image = open_memstream(&quorum, &count);
    CHECK(image && !cetta_oslf_quorum(file, 1, false, NULL, 0, image, err));
    CHECK(count > 2 && !fclose(image));
    for (int buffered = 0; buffered <= 1; ++buffered) for (int trial = 0; trial < 7; ++trial) {
        char storage[23];
        FILE *out = fmemopen(storage, sizeof(storage), "w");
        CHECK(out);
        if (!buffered) CHECK(!setvbuf(out, NULL, _IONBF, 0));
        int status;
        switch (trial) {
        case 0: status = cetta_oslf_transform_image(input, len, out, err); break;
        case 1: status = cetta_oslf_transform_run(input, len, NULL, 0, out, err); break;
        case 2: status = cetta_oslf_transform_run(input, len, proof, bytes, out, err); break;
        case 3: status = cetta_oslf_transform_run(input, len, proof, bytes - 2, out, err); break;
        case 4: status = cetta_oslf_quorum(file, 1, false, NULL, 0, out, err); break;
        case 5: status = cetta_oslf_quorum(file, 1, true, NULL, 0, out, err); break;
        default: status = cetta_oslf_quorum(file, 1, true, quorum, count, out, err); break;
        }
        CHECK(status == 1 && ferror(out));
        fclose(out);
    }
    free(proof);
    free(quorum);
}

int main(void) {
    FILE *err = tmpfile();
    CHECK(err);
    const char *samples[] = {
        "examples/oslf/channels.tcalc", "examples/oslf/counters.tcalc",
        "examples/oslf/dispatch.tcalc", "examples/oslf/parallel.tcalc"
    };
    CeArena arena = {0};
    CeError diagnostic = {0};
    size_t total = 0;
    for (size_t i = 0; i < sizeof(samples)/sizeof(*samples); ++i) {
        CeText input;
        CHECK(ce_read_file(&arena, samples[i], &input, &diagnostic));
        total += exercise((const char *)input.data, err);
    }
    total += exercise("(step one)(space set)(transform run (take (job $id $k)) (make (reply (@apply $k unit))))"
                      "(job a (ignored. (guestA. (pack guestA))))(job b (ignored. (guestB. (pack guestB))))", err);
    ce_arena_free(&arena);
    short_outputs(err);
    CHECK(!fclose(err));
    printf("Order proof replay preserved outcomes at %zu allocation refusals. "
           "All 14 short output streams were detected.\n", total);
    return 0;
}
