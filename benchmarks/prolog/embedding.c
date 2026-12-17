#define _POSIX_C_SOURCE 200809L
#include "native/prolog/atoms.h"
#include "term_domain.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <inttypes.h>

static double cpu(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t));
    return t.tv_sec * 1000. + t.tv_nsec / 1000000.;
}
static uint64_t answers(PlSession *p, Atom *goal, Atom *project, Arena *a, int check, int count) {
    assert(cetta_prolog_query_atoms(p, goal, project));
    PlStatus status;
    int seen = 0;
    uint64_t sum = 0;
    while ((status = cetta_prolog_next(p, -1)) == PL_ANSWER) {
        ArenaMark m = arena_mark(a);
        Atom *v = cetta_prolog_answer_atom(p, a);
        assert(v && v->kind == ATOM_GROUNDED && v->ground.gkind == GV_INT);
        assert(v->ground.ival == (check < 0 ? seen : check));
        ++seen;
        sum += v->ground.ival;
        arena_reset(a, m);
    }
    assert(status == PL_DONE && seen == count);
    cetta_prolog_close(p);
    return sum;
}

static double rules(PlSession *p, Arena *a, const char *name, Atom *key, Atom *tag, Atom *x, int n,
                    int k, uint64_t expected) {
    Atom *pred = atom_symbol(a, name);
    uint64_t sum = 0;
    double start = cpu();
    for (int i = 0; i < k; i++) {
        ArenaMark m = arena_mark(a);
        int target = ((uint64_t)i * 65537u + 17u) % n;
        Atom *needle = atom_expr3(a, key, tag, atom_int(a, target));
        sum += answers(p, atom_expr3(a, pred, needle, x), x, a, target, 1);
        arena_reset(a, m);
    }
    assert(sum == expected);
    return (cpu() - start) * 1000 / k;
}

/* Pass a varying constructor key and check every projected answer.
 * A separate domain exercises symbol and term transport. */
static void panel(bool shared, int n, int k) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p =
        shared ? cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO)
               : cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p);
    static const char definitions[] = "item(Key,I) :- row(I,Key).\n"
                                      "joined(Key,V) :- item(Key,I), row(I,key(t,V)).\n";
    char *source = calloc(64u * n + sizeof(definitions), 1);
    assert(source);
    size_t off = 0;
    for (int i = 0; i < n; i++)
        off += sprintf(source + off, "row(%d,key(t,%d)).\n", i, i);
    memcpy(source + off, definitions, sizeof(definitions));
    double start = cpu();
    assert(!cetta_prolog_load(p, NULL, source));
    double loaded = cpu();
    free(source);
    Arena a;
    arena_init_detached(&a);
    Atom *pred = atom_symbol(&a, "row"), *key = atom_symbol(&a, "key"), *tag = atom_symbol(&a, "t");
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *all = atom_expr3(&a, pred, x, y);
    Atom *first = atom_expr3(&a, pred, x, atom_expr3(&a, key, tag, atom_int(&a, n - 1)));
    assert(answers(p, first, x, &a, n - 1, 1) == (uint64_t)n - 1);
    double cold = cpu();
    uint64_t sum = 0, expected = 0;
    for (int i = 0; i < k; i++) {
        ArenaMark m = arena_mark(&a);
        int target = ((uint64_t)i * 65537u + 17u) % n;
        Atom *needle = atom_expr3(&a, key, tag, atom_int(&a, target));
        sum += answers(p, atom_expr3(&a, pred, x, needle), x, &a, target, 1);
        expected += target;
        arena_reset(&a, m);
    }
    double probed = cpu();
    assert(sum == expected);
    for (int i = 0; i < 10; i++)
        assert(answers(p, all, x, &a, -1, n) == (uint64_t)n * (n - 1) / 2);
    double enumerated = cpu();
    double forward = rules(p, &a, "item", key, tag, x, n, k, expected);
    double joined = rules(p, &a, "joined", key, tag, x, n, k, expected);
    printf("%s %d load=%.3f ms first=%.3f ms probes=%.3f us enumeration=%.3f us/answer "
           "rules=%.3f us joined=%.3f us checksum=%" PRIu64 "\n",
           shared ? "shared" : "transfer", n, loaded - start, cold - loaded,
           (probed - cold) * 1000 / k, (enumerated - probed) * 100 / n, forward, joined, sum);
    arena_free(&a);
    cetta_prolog_free(p);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}
int main(void) {
    int sizes[] = {100, 3000, 10000};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
        panel(false, sizes[i], 3000);
        panel(true, sizes[i], 3000);
    }
    return 0;
}
