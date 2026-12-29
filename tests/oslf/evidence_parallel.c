/* Check native transport, rendezvous at two independent explorers and
 * refuse both pool setup and later work. No timings decide the verdict. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include "tcalc_binder.h"
#include "tcalc_cli.h"
#include "tcalc_pool.h"
#include "tcalc_syntax.h"

#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed at %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static atomic_uint created, runs;
static atomic_uint_fast64_t spent;
static unsigned refuse_create, refuse_run;
static bool rendezvous, refuse_private;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static unsigned arrived;
static pthread_t first_thread;
static TcTerms *first_terms;

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*fn)(void *), void *arg) {
    if (atomic_fetch_add(&created, 1) + 1 == refuse_create) return EAGAIN;
    return __real_pthread_create(thread, attr, fn, arg);
}

TcOutcomes *__real_tc_explore(TcProgram *, const TcInterpretation *);
TcOutcomes *__wrap_tc_explore(TcProgram *program, const TcInterpretation *how) {
    if (how->observe == TC_OBSERVE_RUN) {
        unsigned n = atomic_fetch_add(&runs, 1) + 1;
        if (rendezvous && n <= 2) {
            /* The first job stays in its explorer until a different
             * worker has entered the same interface with its own pool. */
            CHECK(!pthread_mutex_lock(&lock));
            if (!arrived) {
                first_thread = pthread_self();
                first_terms = tc_program_terms(program);
                ++arrived;
                struct timespec limit;
                CHECK(!clock_gettime(CLOCK_REALTIME, &limit));
                limit.tv_sec += 20;
                while (arrived < 2) CHECK(!pthread_cond_timedwait(&ready, &lock, &limit));
            } else {
                CHECK(!pthread_equal(first_thread, pthread_self()));
                CHECK(first_terms != tc_program_terms(program));
                ++arrived;
                CHECK(!pthread_cond_broadcast(&ready));
            }
            CHECK(!pthread_mutex_unlock(&lock));
        }
        if (n == refuse_run || refuse_private) return NULL;
    }
    CHECK(how->budget);
    TcOutcomes *result = __real_tc_explore(program, how);
    if (result) {
        CHECK(tc_outcomes_work(result) <= how->budget);
        atomic_fetch_add(&spent, tc_outcomes_work(result));
    }
    return result;
}

static uint64_t reported(const char *text) {
    const char *field = strstr(text, "(work ");
    uint64_t amount;
    CHECK(field && sscanf(field, "(work %" SCNu64 ")", &amount) == 1 && !strstr(field + 1, "(work "));
    return amount;
}

static bool same_except_work(const char *a, const char *b) {
    const char *x = strstr(a, "(work "), *y = strstr(b, "(work ");
    return x && y && x-a == y-b && !memcmp(a,b,(size_t)(x-a)) &&
           !strcmp(strchr(x, ')'), strchr(y, ')'));
}

/* The independent charge meter above sees every real exploration.
 * A declined checked proposal must never buy a second full budget. */
static void bounded(const char *text, uint32_t workers, unsigned limit, bool deliveries) {
    const TcalcPlanner *planner = cetta_oslf_transform_default();
    FILE *err = tmpfile();
    CHECK(err);
    for (unsigned cap = 1; cap <= limit; ++cap) {
        char profile[48], *result = NULL;
        size_t bytes;
        CHECK(snprintf(profile, sizeof(profile), "budget=%u", cap) > 0);
        TcalcWork paid;
        TcalcRunOptions options = {.planner=planner, .workers=workers, .receipt=&paid};
        FILE *out = open_memstream(&result, &bytes);
        atomic_store(&spent, 0);
        CHECK(out && !tcalc_run_text_options(text, strlen(text), "tcalc", profile, NULL, &options, out, err));
        CHECK(!fclose(out) && bytes && paid.planning);
        CHECK(paid.planning <= cetta_oslf_transform_planning_limit(cap));
        uint64_t real = atomic_load(&spent);
        CHECK(reported(result) == real && tcalc_work_spent(paid) == real && real <= cap);
        CHECK(paid.discarded <= real);
        if (deliveries) {
            bool done = cap >= 10;
            CHECK((strstr(result, "(finished true)") != NULL) == done);
            CHECK((strstr(result, "(outcome ") != NULL) == done);
            if (!done) CHECK(real == cap && paid.discarded + paid.ordinary == cap);
            if (cap == 9) CHECK(paid.prefix == 7 && paid.residual == 2 && paid.discarded == cap);
            if (cap == 10) CHECK(paid.prefix == 7 && paid.residual == 3 && !paid.discarded);
        }
        free(result);
    }
    CHECK(!ftell(err) && !fclose(err));
}

static char *display(TcTerms *t, TcTerm term, TcSpelling names) {
    size_t n;
    char *text = NULL;
    FILE *out = open_memstream(&text, &n);
    CHECK(out);
    tc_print_spelling(t, term, names, out);
    CHECK(!fclose(out) && n);
    return text;
}

static bool debit_copy(void *context, uint64_t units) {
    uint64_t *left = context;
    if (units > *left) return false;
    *left -= units;
    return true;
}

static void transfer_test(void) {
    const char *input =
        "(seed (x. (inner. (pair x inner))) \"payload\" -7 1234567890123456789012345)"
        "(seed (u. (v. (pair u v))) \"payload\" -7 1234567890123456789012345)";
    TcTerms *source = tc_terms_new(), *target = tc_terms_new();
    CHECK(source && target);
    CHECK(tc_symbol(target, "reserved", 8));
    TcSyntaxError error;
    TcDeclarations declarations;
    TcProgram *program = tc_read_program(source, input, strlen(input), &declarations, &error);
    CHECK(program);
    size_t count;
    const TcTerm *atoms = tc_program_atoms(program, &count);
    CHECK(count == 2 && atoms[0] == atoms[1]);
    TcTerms *overlay = tc_terms_new_overlay(source);
    CHECK(overlay && !tc_transfer_open(overlay, target) && !tc_transfer_open(source, overlay));
    tc_terms_free(overlay);
    TcTransfer *copy = tc_transfer_open(source, target);
    CHECK(copy && !tc_transfer_open(source, source));
    TcTerm seed = tc_transfer_term(copy, atoms[0]);
    CHECK(seed && seed == tc_transfer_term(copy, atoms[1]));
    CHECK(tc_kind(target, tc_item(target, seed, 2)) == TC_STRING);
    CHECK(tc_kind(target, tc_item(target, seed, 4)) == TC_BIG_INTEGER);
    CHECK(tc_value(target, tc_item(target, seed, 3)) == -7);
    CHECK(tc_binder_tag(target, tc_item(target, seed, 1)) == TC_BINDER_LAMBDA);
    TcSpelling labels[2];
    char *written[2];
    for (uint32_t i = 0; i < 2; ++i) {
        TcSpelling original = tc_spell_get(source, tc_program_spellings(program), atoms[i], i, 0);
        written[i] = display(source, atoms[i], original);
        labels[i] = tc_transfer_spelling(copy, original);
        CHECK(labels[i]);
    }
    CHECK(strcmp(written[0], written[1]));
    tc_transfer_close(copy);
    free(declarations.region);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);

    /* A linearly sized DAG with exponentially many syntax paths. */
    TcTerm top = tc_integer(source, 7), head = tc_symbol(source, "pair", 4);
    for (size_t i = 0; i < 8192; ++i) {
        TcTerm nodes[] = {head, top, top};
        CHECK((top = tc_expression(source, nodes, 3)) != 0);
    }
    char payload[128] = {0};
    TcTerm word = tc_string(source, payload, sizeof(payload));
    CHECK(word);
    copy = tc_transfer_open(source, target);
    CHECK(copy);
    uint64_t remaining = 3;
    tc_transfer_meter(copy, debit_copy, &remaining);
    CHECK(!tc_transfer_term(copy, top) && remaining == 3);
    /* Each newly visited pair has three edges. The repeated subtree
     * costs once, and neither a repeated edge nor a second request
     * can expand the shared graph into a tree. */
    remaining = 8192 * 4 + 2;
    TcTerm copied = tc_transfer_term(copy, top);
    CHECK(copied && !remaining && tc_transfer_term(copy, top) == copied);
    remaining = 2;
    CHECK(!tc_transfer_term(copy, word) && remaining == 2);
    remaining = 3;
    CHECK(tc_transfer_term(copy, word) && !remaining);
    top = copied;
    tc_transfer_close(copy);
    tc_terms_free(source);
    for (size_t i = 0; i < 8192; ++i) {
        CHECK(tc_length(target, top) == 3 && tc_item(target, top, 1) == tc_item(target, top, 2));
        top = tc_item(target, top, 1);
    }
    CHECK(tc_kind(target, top) == TC_INTEGER && tc_value(target, top) == 7);
    for (uint32_t i = 0; i < 2; ++i) {
        char *readback = display(target, seed, labels[i]);
        CHECK(!strcmp(readback, written[i]));
        free(readback);
        free(written[i]);
    }
    tc_terms_free(target);
}

static char *run(const char *text, const char *proof, size_t bytes, uint32_t workers,
                 bool parallel, bool automatic) {
    char *result = NULL, *messages = NULL;
    size_t n, m;
    FILE *out = open_memstream(&result, &n), *err = open_memstream(&messages, &m);
    CHECK(out && err);
    atomic_store(&created, 0);
    atomic_store(&runs, 0);
    atomic_store(&spent, 0);
    arrived = 0;
    int status = automatic
        ? cetta_oslf_transform_auto(text, strlen(text), NULL, workers, out, err)
        : cetta_oslf_transform_run_threads(text, strlen(text), proof, bytes, workers, out, err);
    CHECK(!status);
    CHECK(!fclose(out) && !fclose(err));
    CHECK((strstr(messages, "independent groups") != NULL) == parallel);
    CHECK(reported(result) == atomic_load(&spent));
    free(messages);
    CHECK(strstr(result, "(finished true)") && strstr(result, "(reply north (deliver b))") &&
          strstr(result, "(reply north (deliver another))") && strstr(result, "(inner. (pair c inner))"));
    return result;
}

typedef struct {
    const char *input, *proof, *expected;
    size_t bytes;
} Call;

/* Deliberately use the same immutable input buffers in concurrent clients.
 * The output streams and every worker table must be private. */
static void *overlapping(void *context) {
    const Call *call = context;
    for (uint32_t i = 0; i < 6; ++i) {
        char *result = NULL, *messages = NULL;
        size_t n, m;
        FILE *out = open_memstream(&result, &n), *err = open_memstream(&messages, &m);
        CHECK(out && err);
        if (i%2)
            CHECK(!cetta_oslf_transform_auto(call->input, strlen(call->input), NULL, 2 + i%3, out, err));
        else
            CHECK(!cetta_oslf_transform_run_threads(call->input, strlen(call->input),
                        call->proof, call->bytes, 2 + i%3, out, err));
        CHECK(!fclose(out) && !fclose(err));
        CHECK(!strcmp(result, call->expected) && strstr(messages, "independent groups"));
        free(result);
        free(messages);
    }
    return NULL;
}

static void stress(const char *text, const char *proof, size_t bytes, const char *expected) {
    Call input = {text, proof, expected, bytes};
    pthread_t threads[4];
    for (size_t i = 0; i < 4; ++i)
        CHECK(!pthread_create(&threads[i], NULL, overlapping, &input));
    for (size_t i = 0; i < 4; ++i) CHECK(!pthread_join(threads[i], NULL));
    puts("Twenty-four overlapping clients shared immutable inputs and produced identical outputs.");
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--overlap"))) return 2;
    transfer_test();
    char input[8192];
    FILE *file = fopen("examples/oslf/channels.tcalc", "r");
    CHECK(file);
    size_t length = fread(input, 1, sizeof(input)-1, file);
    CHECK(feof(file) && !ferror(file) && !fclose(file));
    input[length] = 0;
    char *proof = NULL;
    size_t bytes = 0;
    FILE *out = open_memstream(&proof, &bytes);
    CHECK(out && !cetta_oslf_transform_image(input, length, out, stderr));
    CHECK(!fclose(out) && bytes > 2);
    CHECK(cetta_oslf_transform_run_threads(input, length, proof, bytes, 0, stdout, stderr) == 2);

    char *serial = run(input, proof, bytes, 1, false, false);
    CHECK(!atomic_load(&created));
    char *base = run(input, NULL, 0, 4, false, false);
    CHECK(!atomic_load(&created));
    char *bad = run(input, proof, bytes-2, 4, false, false);
    CHECK(!atomic_load(&created) && !strcmp(base, bad));
    free(bad);
    refuse_private = true;
    char *declined = run(input, NULL, 0, 4, false, true);
    CHECK(atomic_load(&runs) && !strcmp(base, declined));
    free(declined); free(base);
    refuse_private = false;

    long cpus = sysconf(_SC_NPROCESSORS_ONLN);
    if (cpus >= 2) {
        rendezvous = true;
        char *two = run(input, proof, bytes, 2, true, false);
        CHECK(arrived == 2 && atomic_load(&runs) == 3 && atomic_load(&created) == 1);
        char *automatic = run(input, NULL, 0, 2, true, true);
        CHECK(arrived == 2 && atomic_load(&runs) == 3 && atomic_load(&created) == 1);
        CHECK(!strcmp(two, automatic));
        free(automatic);
        rendezvous = false;
        char *many = run(input, proof, bytes, UINT32_MAX, true, false);
        CHECK(!strcmp(two, many) && atomic_load(&created) <= 2);
        if (argc == 2) stress(input, proof, bytes, two);
        free(two); free(many);

        char storage[23];
        FILE *short_out = fmemopen(storage, sizeof(storage), "w"), *err = tmpfile();
        CHECK(short_out && err);
        CHECK(cetta_oslf_transform_run_threads(input, length, proof, bytes, 2, short_out, err) == 1);
        CHECK(ferror(short_out));
        fclose(short_out);
        fclose(err);

        for (unsigned mode = 0; mode < 2; ++mode) {
            for (unsigned i = 1; i <= (cpus >= 3 ? 2u : 1u); ++i) {
                refuse_create = i;
                char *fallback = run(input, proof, bytes, 3, false, mode != 0);
                CHECK(atomic_load(&created) == i && !strcmp(serial, fallback));
                free(fallback);
            }
            refuse_create = 0;
            /* The third job starts after the first two have been merged.
             * Its failure must discard even those completed results. */
            for (unsigned i = 1; i <= 3; ++i) {
                refuse_run = i;
                char *fallback = run(input, proof, bytes, 2, false, mode != 0);
                CHECK(atomic_load(&runs) > i && same_except_work(serial, fallback));
                CHECK(reported(fallback) > reported(serial));
                free(fallback);
            }
            refuse_run = 0;
        }
        puts("Separate simultaneous explorers, failed worker creation and discarded waves passed.");
    }
    for (unsigned workers = 1; workers <= 4; workers *= 2) {
        bounded(input, workers, 260, false);
        bounded("(step one)(rule eval (take (job $n $k)) (make (reply (@apply $k unit))))"
                "(job a (u. (z. (send u z)))) (job b (u. (w. (send u w))))",
                workers, 100, false);
    }
    file = fopen("examples/oslf/parallel.tcalc", "r");
    CHECK(file);
    length = fread(input, 1, sizeof(input)-1, file);
    CHECK(feof(file) && !ferror(file) && !fclose(file));
    input[length] = 0;
    for (unsigned workers = 1; workers <= 4; workers *= 2) bounded(input, workers, 20, true);
    puts("Every real exploration matched one execution allowance across 1140 bounded requests.");
    free(proof); free(serial);
    puts("Native transfer retained both spellings and an 8192-level shared expression.");
    return 0;
}
