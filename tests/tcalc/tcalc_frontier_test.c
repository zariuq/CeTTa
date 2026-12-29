/* Check the cursor directly: a point survives disposal of the reader
 * which forced it, including disposal from an arena cleanup thread. */
#include "tcalc_cli.h"
#include <assert.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

static TcalcProofStream *start(const char *text, uint64_t budget) {
    int status;
    char *copy = strdup(text);
    assert(copy);
    TcalcProofStream *p = tcalc_stream_open(copy, strlen(copy), budget, stderr, &status);
    free(copy);
    assert(!status && p);
    return p;
}

static void same(TcalcStreamView a, TcalcStreamView b) {
    assert(a.state == b.state && a.claims == b.claims && a.advances == b.advances &&
           a.spent == b.spent && a.remaining == b.remaining);
}

static const char repeated[] =
    "(step one) (result-sort A T) (rewrite again (at T (A) ~> (A))) "
    "(derivations T (A) ~>* (A))";

enum { TICKS = 192 };
static void *retire(void *arg) {
    TcalcProofStream **copies = arg;
    for (unsigned i = 0; i < TICKS; ++i) tcalc_stream_close(copies[i]);
    return NULL;
}

static void shared(void) {
    TcalcProofStream *p = start(repeated, 500000);
    TcalcProofStream *origin = tcalc_stream_copy(p);
    TcalcProofStream *copies[TICKS];
    TcTerm seen[TICKS];
    TcalcStreamView positions[TICKS];
    for (unsigned i = 0; i < TICKS; ++i) {
        copies[i] = tcalc_stream_copy(p);
        assert(copies[i] && tcalc_stream_next(p, &seen[i]));
        positions[i] = tcalc_stream_view(p);
        assert(positions[i].state == TC_STREAM_ACTIVE && positions[i].advances == i + 1);
    }
    assert(positions[TICKS - 1].claims > 1);
    tcalc_stream_close(p);
    pthread_t thread;
    assert(!pthread_create(&thread, NULL, retire, copies));
    for (unsigned i = 0; i < TICKS; ++i) {
        TcTerm claim;
        assert(tcalc_stream_next(origin, &claim) && claim == seen[i]);
        same(tcalc_stream_view(origin), positions[i]);
    }
    TcTerm next;
    assert(tcalc_stream_next(origin, &next));
    assert(!pthread_join(thread, NULL));
    tcalc_stream_close(origin);
}

static void terminal(const char *text, uint64_t budget, TcalcStreamState want, uint64_t expected) {
    TcalcProofStream *p = start(text, budget);
    TcalcStreamView v;
    TcTerm claim;
    while ((v = tcalc_stream_view(p)).state == TC_STREAM_ACTIVE) {
        assert(v.advances < 1000);
        assert(tcalc_stream_next(p, &claim));
    }
    assert(v.state == want && v.spent + v.remaining == budget && v.claims == expected);
    assert(tcalc_stream_next(p, &claim) && !claim);
    same(tcalc_stream_view(p), v);
    tcalc_stream_close(p);
}

/* An infinite left branch must not starve a shorter answer. A copy at
 * the fork sees the same suffix, without charging the prefix again. */
static const char transform[] =
    "(step one) (native-binder lam) (job (v. v)) "
    "(transform grow (take (job $x)) (make (job (next $x)))) "
    "(transform choose (take (job $x)) (make (resume $x))) "
    "(transform done (take (resume (w. w))) (make (answer yes)))";

static void transform_frontier(void) {
    const uint64_t limit = 100000;
    TcalcProofStream *reader = start(transform, limit);
    TcTerm claim;
    assert(tcalc_stream_next(reader, &claim) && !claim);
    TcalcStreamView split = tcalc_stream_view(reader);
    assert(split.advances == 1 && split.spent && split.spent + split.remaining == limit);
    TcalcProofStream *other = tcalc_stream_copy(reader);
    assert(other);
    TcalcStreamView end = split;
    while (end.state == TC_STREAM_ACTIVE) {
        assert(end.advances < 100);
        assert(tcalc_stream_next(reader, &claim));
        end = tcalc_stream_view(reader);
    }
    assert(end.state == TC_STREAM_DONE && claim && end.claims == 1 && end.spent > split.spent);
    assert(end.spent + end.remaining == limit);
    same(tcalc_stream_view(other), split);
    FILE *word = tmpfile(), *direct = tmpfile(), *err = tmpfile();
    assert(word && direct && err && tcalc_stream_write(reader, claim, word));
    tcalc_stream_close(reader);
    TcTerm from_copy = 0;
    for (uint64_t i = split.advances; i < end.advances; ++i) {
        assert(!from_copy && tcalc_stream_next(other, &from_copy));
    }
    same(tcalc_stream_view(other), end);
    assert(from_copy == claim);
    tcalc_stream_close(other);
    assert(!tcalc_run_text(transform, strlen(transform), "tcalc",
                           "shortest=answer,record=steps,budget=100000", direct, err));
    rewind(word); rewind(direct);
    char path[512], line[1024], spent[64];
    assert(fgets(path, sizeof path, word) && strstr(path, "\"choose\"") && strstr(path, "\"done\""));
    assert(!strstr(path, "\"grow\""));
    bool steps = false, work = false;
    snprintf(spent, sizeof spent, "(work %llu)", (unsigned long long)end.spent);
    while (fgets(line, sizeof line, direct)) {
        if (!strcmp(line, path)) steps = true;
        if (strstr(line, spent)) work = true;
    }
    assert(steps && work && !ftell(err));
    fclose(word); fclose(direct); fclose(err);
    terminal(transform, end.spent - 1, TC_STREAM_INCOMPLETE, 0);
    terminal(transform, end.spent, TC_STREAM_DONE, 1);
    terminal("(step one) (blocked) (transform cycle (take (blocked)) (make (blocked)))",
             limit, TC_STREAM_DONE, 0);
    terminal("(step one) (answer $x)", limit, TC_STREAM_INCOMPLETE, 0);
    terminal("(step one) (answer x) (extra)", limit, TC_STREAM_DONE, 0);
}

int main(void) {
    transform_frontier();
    shared();
    terminal("(step one) (result-sort A T) (prove T (A) ~>* (A))", 100, TC_STREAM_DONE, 1);
    terminal("(step one) (result-sort A T) (prove T (A) ~> (A))", 100, TC_STREAM_DONE, 0);
    terminal(repeated, 1, TC_STREAM_INCOMPLETE, 0);
    puts("PASS: shared proof prefix, concurrent retirement and stable terminal states");
    return 0;
}
