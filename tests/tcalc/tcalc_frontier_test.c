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

int main(void) {
    shared();
    terminal("(step one) (result-sort A T) (prove T (A) ~>* (A))", 100, TC_STREAM_DONE, 1);
    terminal("(step one) (result-sort A T) (prove T (A) ~> (A))", 100, TC_STREAM_DONE, 0);
    terminal(repeated, 1, TC_STREAM_INCOMPLETE, 0);
    puts("PASS: shared proof prefix, concurrent retirement and stable terminal states");
    return 0;
}
