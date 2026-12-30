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
           a.spent == b.spent && a.remaining == b.remaining && a.outcomes == b.outcomes &&
           a.reached == b.reached && a.terminals == b.terminals &&
           a.probes == b.probes && a.met == b.met && a.decided == b.decided);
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

/* Every cut of the same search must resume with the same charge. The
 * complete observation is published only after the
 * last expansion, even when one terminal was discovered earlier. */
static void outcomes(const char *text, uint64_t budget, TcalcStreamState want,
                     uint64_t terminal_count, bool cyclic, bool probes) {
    char profile[64];
    snprintf(profile, sizeof profile, "budget=%llu,binders=indices", (unsigned long long)budget);
    size_t bytes = 0;
    char *whole = NULL;
    FILE *f = open_memstream(&whole, &bytes);
    assert(f && tcalc_run_text(text, strlen(text), "tcalc", profile, f, stderr) == 0);
    assert(!fclose(f) && bytes && !!strstr(whole, "(cycle true)") == cyclic);

    int status;
    char *source = strdup(text);
    assert(source);
    TcalcProofStream *p = (probes ? tcalc_probes_open : tcalc_outcomes_open)(
        source, strlen(source), budget, stderr, &status);
    free(source);
    assert(p && !status);
    enum { LIMIT = 512 };
    TcalcProofStream *cuts[LIMIT];
    TcalcStreamView seen[LIMIT];
    size_t n = 0;
    bool emitted;
    char *report = NULL;
    size_t size = 0;
    f = open_memstream(&report, &size);
    assert(f);
    for (;;) {
        assert(n < LIMIT);
        TcalcStreamView before = tcalc_stream_view(p);
        cuts[n] = tcalc_stream_copy(p);
        assert(cuts[n] && tcalc_stream_visit(p, f, &emitted));
        TcalcStreamView v = seen[n++] = tcalc_stream_view(p);
        assert(v.outcomes && v.advances == n && v.remaining + v.spent == budget);
        assert(v.probes == probes && v.spent >= before.spent);
        if (probes) {
            assert(v.met >= before.met && v.decided >= before.decided);
            assert(v.met - before.met + v.decided - before.decided <= 1);
        }
        assert(v.reached >= v.terminals && v.claims == (unsigned)emitted);
        assert(!fflush(f));
        if (emitted) {
            assert(v.state == want && v.terminals == terminal_count);
            break;
        }
        assert(v.state == TC_STREAM_ACTIVE && !size);
    }
    assert(tcalc_stream_visit(p, f, &emitted) && !emitted);
    same(seen[n - 1], tcalc_stream_view(p));
    tcalc_stream_close(p);
    assert(!fclose(f) && size == bytes && !memcmp(report, whole, bytes));
    free(whole);
    for (size_t i = 0; i < n; ++i) {
        char *again = NULL;
        size_t used = 0;
        f = open_memstream(&again, &used);
        assert(f);
        for (size_t j = i; j < n; ++j) {
            assert(tcalc_stream_visit(cuts[i], f, &emitted) && emitted == (j + 1 == n));
            same(seen[j], tcalc_stream_view(cuts[i]));
        }
        assert(!fclose(f) && used == size && !memcmp(again, report, size));
        tcalc_stream_close(cuts[i]);
        free(again);
    }
    free(report);
}

static void outcome_cuts(void) {
    const char *split = "(step one) (A) (transform left (take (A)) (make (B))) "
                        "(transform right (take (A)) (make (C))) (transform last (take (B)) (make (D)))";
    for (unsigned i = 0; i < 2; ++i) {
        outcomes(split, 100, TC_STREAM_DONE, 2, false, i);
        outcomes(split, 1, TC_STREAM_INCOMPLETE, 0, false, i);
        outcomes("(step one) (A) (transform again (take (A)) (make (A)))", 30, TC_STREAM_DONE, 0, true, i);
        outcomes("(step one) (water) (water) (whenever (take (water)) (make (tea)))",
                 1000, TC_STREAM_DONE, 1, false, i);
        outcomes("(step one) (p 1) (p 2) (stop 1) "
                 "(await (x. (clauses (take (p x)) (absent (stop x)) (make (q x)))))",
                 1000, TC_STREAM_DONE, 1, false, i);
        outcomes("(step one) (p a) (p b) (q b 2) (q b 3) (q c 4) (go) "
                 "(transform join (take (go)) (read (p $x) (q $x $y)) (make (done $x $y)))",
                 1000, TC_STREAM_DONE, 2, false, i);
        /* Advancing the second bag must not overwrite the remaining
         * choices of the first one, including a failed alignment. */
        const char *bags = "(step one) (go) (L (bag a a b)) (R (bag u v)) "
                           "(transform pair (take (go) (L (bag $a a $b)) (R (bag $c $d))) "
                           "(make (answer $a $b $c $d)))";
        outcomes(bags, 9999, TC_STREAM_DONE, 4, false, i);
        outcomes(bags, 9, TC_STREAM_INCOMPLETE, 0, false, i);
        outcomes("(step one) (req 1) (req 2) "
                 "(whenever (x. (y. (clauses (take (req x)) (make (tag x y))))))",
                 1000, TC_STREAM_DONE, 1, false, i);
    }
    int status;
    TcalcProofStream *p = tcalc_outcomes_open(split, strlen(split), 100, stderr, &status);
    bool emitted;
    assert(p && !status && tcalc_stream_visit(p, stderr, &emitted) && !emitted);
    tcalc_stream_close(p);   /* all owners gone before completion */
}

/* One terminal reached by many different matches. Force several
 * storage blocks before the second reader visits any of them. */
static void nested_join(void) {
    char *program = NULL;
    size_t length = 0;
    FILE *text = open_memstream(&program, &length);
    assert(text);
    enum { WIDTH = 40, MAX_VISITS = 20000 };
    fputs("(step one) (go)", text);
    for (unsigned i = 0; i < WIDTH; ++i) fprintf(text, " (L %u) (R %u)", i, i);
    fputs(" (transform join (take (go)) (read (L $x) (R $y)) (make (done)))", text);
    assert(!fclose(text));
    int status;
    TcalcProofStream *a = tcalc_probes_open(program, length, 90000, stderr, &status);
    free(program);
    assert(a && !status);
    TcalcProofStream *b = tcalc_stream_copy(a);
    TcalcStreamView *cuts = calloc(MAX_VISITS, sizeof *cuts);
    char *report = NULL;
    size_t bytes = 0;
    FILE *out = open_memstream(&report, &bytes);
    assert(b && cuts && out);
    size_t n = 0;
    bool emitted;
    do {
        TcalcStreamView before = tcalc_stream_view(a);
        assert(n < MAX_VISITS && tcalc_stream_visit(a, out, &emitted));
        TcalcStreamView now = cuts[n++] = tcalc_stream_view(a);
        assert(now.advances == n && now.remaining + now.spent == 90000);
        assert(now.met >= before.met && now.decided >= before.decided);
        assert(now.met - before.met + now.decided - before.decided <= 1);
        if (now.decided < WIDTH * WIDTH) assert(now.reached == 1 && !now.terminals);
    } while (!emitted);
    assert(n > WIDTH * WIDTH && cuts[n-1].decided == WIDTH * WIDTH);
    assert(cuts[n-1].terminals == 1 && cuts[n-1].reached == 2);
    assert(tcalc_stream_view(b).advances == 0);
    assert(fflush(out) == 0 && bytes);
    size_t first = bytes;
    tcalc_stream_close(a);
    for (size_t i = 0; i < n; ++i) {
        assert(tcalc_stream_visit(b, out, &emitted) && emitted == (i + 1 == n));
        same(cuts[i], tcalc_stream_view(b));
        if (i % 43 == 7 && i + 2 < n) {
            TcalcProofStream *f = tcalc_stream_copy(b);
            assert(f && tcalc_stream_visit(f, out, &emitted));
            same(cuts[i+1], tcalc_stream_view(f));
            same(cuts[i], tcalc_stream_view(b));
            tcalc_stream_close(f);
        }
    }
    assert(!fclose(out) && bytes == 2 * first && !memcmp(report, report + first, first));
    free(cuts);
    free(report);
    tcalc_stream_close(b);
}

int main(void) {
    transform_frontier();
    shared();
    outcome_cuts();
    nested_join();
    terminal("(step one) (result-sort A T) (prove T (A) ~>* (A))", 100, TC_STREAM_DONE, 1);
    terminal("(step one) (result-sort A T) (prove T (A) ~> (A))", 100, TC_STREAM_DONE, 0);
    terminal(repeated, 1, TC_STREAM_INCOMPLETE, 0);
    puts("PASS: state and probe cuts, scoped receivers, collection choices, shared proof prefix and retirement");
    return 0;
}
