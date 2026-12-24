/* Commands on a store that others write too.
 *
 * A command starts from what its store holds when it starts. The reader may
 * keep what it has read before and follow the changes that the store tells;
 * no answer, no published atom and no occurrence number may show it.
 *
 *   sequences  random sequences of commands and questions, with changes by
 *              others between them, on a store that is read afresh for every
 *              command and on one that tells its changes: the same text,
 *              whether the store numbers its atoms or not.
 *   sessions   a second session on the same store, and one on another store
 *              with the same atoms and the same revisions, run between two
 *              commands of the first.
 *   changes    the store changes at each call of its operations in turn, in a
 *              way that it tells or not: a published atom always follows from
 *              what the store then holds, no answer joins atoms of two
 *              contents, and what follows reads the store as it is, unless
 *              the change came while a command was reading and ended the run.
 *   growth     the atoms imported by k commands on a store of n atoms grow
 *              with n + k, not with n * k, whether they take the oldest atoms
 *              or the newest. */
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

enum { ROOM = 1024, TAKES = 4 };

typedef struct {
    uint64_t before;            /* the revision before it; the next one is after it */
    TcOccurrence taken[TAKES];
    size_t ntaken;
    bool told;
} Change;

typedef struct Session Session;

typedef struct {
    TcTerms *terms;
    TcTerm atom[ROOM];
    uint64_t copies[ROOM], number[ROOM], numbered;
    size_t count;
    uint64_t revision;
    Change *change;
    size_t changes;
    bool stable, numbers;
    size_t calls, change_at;   /* the call at which each `(at N old)` becomes `(at N new)` */
    bool tells;                /* it takes the old ones and puts the new ones, and tells it */
    size_t imports;
    Session *between;          /* run when a command makes (Other session) */
} Store;

struct Session {
    TcJudgments *judgments;
    TcProgram *program;
    Store *store;
    FILE *out;
};

static TcTerm word(TcTerms *terms, const char *text) { return tc_symbol(terms, text, strlen(text)); }

static bool headed(const TcTerms *terms, TcTerm atom, TcTerm head) {
    return tc_kind(terms, atom) == TC_EXPRESSION && tc_length(terms, atom) && tc_item(terms, atom, 0) == head;
}

static Change *begin(Store *store) {
    store->change = realloc(store->change, (store->changes + 1) * sizeof *store->change);
    assert(store->change);
    store->change[store->changes] = (Change){.before = store->revision++, .told = true};
    return &store->change[store->changes++];
}

/* A copy leaves, and its place stays, empty after the last one. */
static void take_at(Store *store, Change *change, size_t at) {
    assert(at < store->count && store->copies[at] && change->ntaken < TAKES);
    change->taken[change->ntaken++] = at;
    --store->copies[at];
}

/* The empty places leave the list, which the store cannot tell. */
static void close_up(Store *store) {
    begin(store)->told = false;
    size_t n = 0;
    for (size_t i = 0; i < store->count; ++i)
        if (store->copies[i]) {
            store->atom[n] = store->atom[i];
            store->number[n] = store->number[i];
            store->copies[n++] = store->copies[i];
        }
    store->count = n;
}

static void put_copies(Store *store, TcTerm atom, uint64_t copies) {
    assert(store->count < ROOM);
    store->atom[store->count] = atom;
    store->copies[store->count] = copies;
    store->number[store->count++] = store->numbered + 1;
    store->numbered += copies;
}

static void put(Store *store, TcTerm atom) { put_copies(store, atom, 1); }

/* Between two others there is no number, so all atoms get new ones. */
static void insert(Store *store, size_t at, TcTerm atom, uint64_t copies) {
    Store old = *store;
    store->count = 0;
    for (size_t i = 0; i <= old.count; ++i) {
        if (i == at) put_copies(store, atom, copies);
        if (i < old.count) put_copies(store, old.atom[i], old.copies[i]);
    }
}

/* Somebody else takes an atom. */
static void other_takes(Store *store, TcTerm atom) {
    for (size_t at = 0; at < store->count; ++at)
        if (store->atom[at] == atom && store->copies[at]) { take_at(store, begin(store), at); return; }
}

static void turn_new(Store *store) {
    TcTerm at_word = word(store->terms, "at"), new_word = word(store->terms, "new"), made[TAKES];
    size_t nmade = 0;
    Change *change = begin(store);
    change->told = store->tells;
    for (size_t i = store->count; i-- > 0;) {
        if (!store->copies[i] || !headed(store->terms, store->atom[i], at_word)) continue;
        TcTerm items[] = {at_word, tc_item(store->terms, store->atom[i], 1), new_word};
        TcTerm atom = tc_expression(store->terms, items, 3);
        assert(atom && nmade < TAKES);
        if (store->tells) {
            made[nmade++] = atom;
            take_at(store, change, i);
        } else store->atom[i] = atom;
    }
    while (nmade) put(store, made[--nmade]);
}

static void called(Store *store) {
    if (++store->calls == store->change_at) turn_new(store);
}

static size_t store_size(void *data) { called(data); return ((Store *)data)->count; }
static uint64_t store_revision(void *data) { called(data); return ((Store *)data)->revision; }
static uint64_t store_copies(void *data, TcOccurrence at) {
    called(data);
    return at < ((Store *)data)->count ? ((Store *)data)->copies[at] : 1;
}

static uint64_t store_number(void *data, TcOccurrence at) {
    called(data);
    return at < ((Store *)data)->count ? ((Store *)data)->number[at] : 1;
}

static bool store_change(void *data, uint64_t revision, TcStoreChange *out) {
    called(data);
    const Store *store = data;
    for (size_t i = 0; i < store->changes; ++i) {
        const Change *change = &store->change[i];
        if (change->before != revision) continue;
        *out = (TcStoreChange){.revision = revision + 1, .taken = change->taken, .ntaken = change->ntaken};
        return change->told;
    }
    return false;
}

static TcStoreStatus store_import(void *data, TcDecideScope *scope, TcTerms *terms, TcOccurrence at, TcTerm *out) {
    (void)scope;
    (void)terms;
    called(data);
    Store *store = data;
    if (at >= store->count || !store->copies[at]) return TC_STORE_INVALIDATED;
    ++store->imports;
    *out = store->atom[at];
    return TC_STORE_READY;
}

static void run_session(Session *session);

/* What a command makes is put into the store. `(Other CHANGE)` stands for
 * somebody else, who makes the change in the same moment. An atom that they
 * insert among the others is a change that the store cannot tell. */
static TcCommitStatus store_commit(void *data, const TcTerms *terms, const TcOccurrence *taken, size_t ntaken,
                                   const TcTerm *made, size_t nmade) {
    Store *store = data;
    TcTerm other = word(store->terms, "Other"), fact = word(store->terms, "fact");
    TcTerm seen = word(store->terms, "seen"), at_word = word(store->terms, "at");
    for (size_t i = 0; i < nmade; ++i)
        if (headed(terms, made[i], other) && tc_item(terms, made[i], 1) == word(store->terms, "refuse"))
            return TC_COMMIT_REFUSED;
    Change *own = begin(store);
    for (size_t i = 0; i < ntaken; ++i) take_at(store, own, taken[i]);
    /* A command puts its own atoms first, and others come after it. */
    for (size_t i = 0; i < nmade; ++i)
        if (!headed(terms, made[i], other)) put(store, made[i]);
    for (size_t i = 0; i < nmade; ++i) {
        if (headed(terms, made[i], seen)) {
            TcTerm items[] = {at_word, tc_integer(store->terms, 1), tc_item(terms, made[i], 1)};
            TcTerm holds = tc_expression(store->terms, items, 3);
            bool found = false;
            for (size_t k = 0; k < store->count; ++k) found |= store->atom[k] == holds && store->copies[k];
            assert(found);
        }
        if (!headed(terms, made[i], other)) continue;
        TcTerm change = tc_item(terms, made[i], 1);
        if (change == word(store->terms, "session")) { run_session(store->between); continue; }
        if (change == word(store->terms, "close")) { close_up(store); continue; }
        TcTerm items[] = {fact, tc_item(terms, change, 1)}, atom = tc_expression(store->terms, items, 2);
        if (headed(terms, change, word(store->terms, "take"))) other_takes(store, atom);
        else if (headed(terms, change, word(store->terms, "put"))) {
            begin(store);
            put(store, atom);
        } else {
            assert(headed(terms, change, word(store->terms, "insert")));
            begin(store)->told = false;
            insert(store, store->count / 2, atom, 2);
        }
    }
    return TC_COMMIT_DONE;
}

static void run_session(Session *session) {
    TcJudgmentStore host = {
        .ops = {.store = session->store, .import = store_import, .copies = store_copies, .commit = store_commit},
        .size = store_size, .revision = store_revision, .change = store_change,
        .number = session->store->numbers ? store_number : NULL, .stable_imports = session->store->stable};
    TcInterpretation how = {.budget = 100000};
    assert(session->judgments);
    int status = tc_judgments_run_on(session->judgments, session->program, &how, &host, session->out, session->out);
    fprintf(session->out, "(status %d)\n", status);
}

static const char declarations[] =
    "(native-binder lam)\n"
    "(mode facts (in) (out $x))\n"
    "(mode both (in) (out $x $y))\n"
    "(infer facts (read (fact $x)) --- (facts $x))\n"
    "(infer both (read (at 1 $x)) (read (at 2 $y)) --- (both $x $y))\n"
    "(admit adds (read (add $x)) --- (fact $x))\n"
    "(admit drops (read (drop $x)) (take (fact $x)) --- (gone $x))\n"
    "(admit uses (read (use $x)) (take (note $x)) --- (used $x))\n"
    "(admit turns (read (turn $x $y)) (take (fact $x)) --- (fact $y))\n"
    "(admit joins (read (join $x $y)) (read (fact $x)) (read (fact $y)) --- (fact (pair $x $y)))\n"
    "(admit merges (read (merge $x $y)) (take (fact $x)) (take (fact $y)) --- (fact (box $x $y)))\n"
    "(admit fails (read (fail $x)) (take (fact $x)) (read (fact nobody)) --- (fact never))\n"
    "(admit sees (read (see)) (read (at 1 $x)) (read (at 2 $x)) --- (seen $x))\n"
    "(admit others (read (other $x)) --- (Other $x))\n";

typedef enum { AFRESH, STABLE, NUMBERS } StoreKind;

/* The text of a program's run on a store that holds ATOMS at first. */
static char *run_text(const char *commands, const char *atoms, unsigned kind, size_t change_at, bool tells, Store *kept,
                      const char *second, char **second_text) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    char *text = NULL;
    size_t length = 0;
    FILE *whole = open_memstream(&text, &length);
    assert(whole);
    fprintf(whole, "%s%s\n%s\n", atoms, declarations, commands);
    fclose(whole);
    TcDeclarations read;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &read, &error);
    assert(program && read.judgments);
    Store *store = calloc(2, sizeof *store), *elsewhere = store + 1;
    assert(store);
    size_t count;
    const TcTerm *given = tc_program_atoms(program, &count);
    for (size_t i = 0; i < 2; ++i) {
        store[i].terms = terms;
        store[i].stable = kind & STABLE;
        store[i].numbers = kind & NUMBERS;
        store[i].revision = 1;
        for (size_t j = 0; j < count; ++j) put(&store[i], given[j]);
    }
    store->change_at = change_at;
    store->tells = tells;
    char *out_text = NULL, *second_out = NULL, *second_source = NULL;
    size_t out_length = 0, second_length = 0, source_length = 0;
    FILE *out = open_memstream(&out_text, &out_length);
    Session main_session = {.judgments = read.judgments, .program = program, .store = store, .out = out};
    Session between = {0};
    TcDeclarations second_read = {0};
    TcProgram *second_program = NULL;
    if (second) {
        FILE *source = open_memstream(&second_source, &source_length);
        assert(source);
        bool same = *second == '=';
        fprintf(source, "%s\n%s\n", declarations, second + 1);
        fclose(source);
        second_program = tc_read_program(terms, second_source, strlen(second_source), &second_read, &error);
        assert(second_program && second_read.judgments);
        between = (Session){.judgments = second_read.judgments, .program = second_program,
                            .store = same ? store : elsewhere, .out = open_memstream(&second_out, &second_length)};
        assert(between.out);
        store->between = &between;
    }
    assert(out);
    run_session(&main_session);
    fclose(out);
    if (between.out) fclose(between.out);
    if (second_text) *second_text = second_out;
    else free(second_out);
    if (kept) *kept = *store;
    if (second_read.judgments) tc_judgments_free(second_read.judgments);
    tc_program_free(second_program);
    free(second_source);
    free(store[0].change);
    free(store[1].change);
    free(store);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
    free(text);
    return out_text;
}

static void same_text(const char *what, const char *program, const char *afresh, const char *kept) {
    if (!strcmp(afresh, kept)) return;
    fprintf(stderr, "FAIL: %s\n--- program\n%s--- read afresh\n%s--- kept\n%s", what, program, afresh, kept);
    exit(1);
}

static uint32_t next_random(uint32_t *seed) {
    *seed = *seed * UINT32_C(1664525) + UINT32_C(1013904223);
    return *seed >> 16;
}

static void check_sequences(void) {
    static const char *const values[] = {"a", "b", "c", "(x. x)", "(y. y)", "(x. (box x a))", "(box a b)"};
    static const char *const forms[] = {
        "(fire add %s)\n", "(fire drop %s)\n", "(fire turn %s %s)\n", "(fire join %s %s)\n", "(fire fail %s)\n",
        "(fire add %s)\n", "(fire merge %s %s)\n", "(query both)\n",
        "(fire other (put %s))\n", "(fire other (take %s))\n", "(fire other (insert %s))\n",
        "(fire other close)\n", "(fire other refuse)\n", "(query facts)\n", "(derive (facts %s))\n"};
    enum { VALUES = sizeof values / sizeof *values, FORMS = sizeof forms / sizeof *forms };
    size_t published = 0, refused = 0, answered = 0;
    for (uint32_t trial = 1; trial <= 200; ++trial) {
        uint32_t seed = trial * UINT32_C(2654435761);
        char commands[4096];
        size_t length = 0;
        for (unsigned i = 0; i < 24; ++i) {
            char line[128];
            const char *x = values[next_random(&seed) % VALUES], *y = values[next_random(&seed) % VALUES];
            const char *form = forms[next_random(&seed) % FORMS];
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wformat-nonliteral"
            int n = snprintf(line, sizeof line, form, x, y);
#pragma GCC diagnostic pop
            assert(n > 0 && (size_t)n < sizeof line && length + (size_t)n < sizeof commands);
            memcpy(commands + length, line, (size_t)n + 1);
            length += (size_t)n;
        }
        const char *atoms = "(fact a) (note b) (fact (x. x)) (fact a) (at 1 a) (note c) (fact b) (fact c) (at 2 b)\n";
        for (unsigned numbers = 0; numbers <= NUMBERS; numbers += NUMBERS) {
            char *afresh = run_text(commands, atoms, numbers | AFRESH, 0, false, NULL, NULL, NULL);
            char *kept = run_text(commands, atoms, numbers | STABLE, 0, false, NULL, NULL, NULL);
            same_text("a sequence of commands", commands, afresh, kept);
            published += strstr(afresh, "(published ") != NULL;
            refused += strstr(afresh, " refused)") != NULL;
            answered += strstr(afresh, "(queried facts answered)") != NULL;
            free(afresh);
            free(kept);
        }
    }
    assert(published > 300 && refused > 300 && answered > 300);
}

static void check_sessions(void) {
    const char *atoms = "(fact a) (fact b)\n";
    const char *commands = "(query facts)\n(fire add c)\n(fire other session)\n(query facts)\n(fire join a d)\n(fire drop a)\n";
    char *second[2], *first[2];
    for (unsigned here = 0; here <= 1; ++here) {
        const char *between = here ? "=(query facts)(fire add d)(fire drop b)(query facts)"
                                   : "!(query facts)(fire add d)(fire drop b)(query facts)";
        for (unsigned stable = 0; stable <= 1; ++stable)
            first[stable] = run_text(commands, atoms, NUMBERS | stable, 0, false, NULL, between, &second[stable]);
        same_text("a session between two commands", commands, first[0], first[1]);
        same_text("the session between them", between, second[0], second[1]);
        /* What the second session wrote is read by the first exactly when
         * both write to the same store. */
        assert((strstr(first[1], "(published (fact (pair a d)))") != NULL) == here);
        assert((strstr(second[1], "(answer facts (arguments c)") != NULL) == here);
        assert(strstr(second[1], "(published (fact d))") && strstr(second[1], "(published (gone b))"));
        for (unsigned stable = 0; stable <= 1; ++stable) { free(first[stable]); free(second[stable]); }
    }
}

static size_t times(const char *text, const char *line) {
    size_t n = 0;
    for (const char *at = text; (at = strstr(at, line)); at += strlen(line)) ++n;
    return n;
}

static void check_changes(void) {
    const char *atoms = "(note a) (at 1 old) (note b) (at 2 old) (note c)\n";
    const char *commands = "(query both)\n(fire see)\n(query both)\n(fire see)\n(fire add a)\n(query both)\n(fire see)\n";
    /* Commands that can fire once only, for each atom that the change left. */
    const char *end_commands = "(fire use a)\n(fire use b)\n(fire use c)\n(fire see)\n(fire use a)\n(fire use b)\n(fire use c)\n";
    char whole[512];
    snprintf(whole, sizeof whole, "%s%s", commands, end_commands);
    for (unsigned how = 0; how < 4; ++how) {
        bool stable = how & 1, tells = how & 2;
        size_t calls = 0, seen_new = 0, ended = 0;
        for (size_t at = 1; ; ++at) {
            Store end;
            char *text = run_text(whole, atoms, NUMBERS | stable, at, tells, &end, NULL, NULL);
            bool mixed = strstr(text, "old new") || strstr(text, "new old");
            bool whole_run = !strstr(text, "error: ");
            ended += !whole_run;
            if (mixed || times(text, " stale)") > 1 || (whole_run && times(text, "(fired use published)") != 3)) {
                fprintf(stderr, "FAIL: a change %sat call %zu\n%s", tells ? "that the store tells " : "", at, text);
                exit(1);
            }
            seen_new += strstr(text, "(published (seen new))") != NULL;
            free(text);
            if (end.calls < at) { calls = at; break; }
        }
        assert(calls > 60 && seen_new > 10 && ended < calls && seen_new + ended > calls / 2);
    }
}

static void check_growth(void) {
    size_t imports[2][2];
    for (unsigned stable = 0; stable <= 1; ++stable)
        for (unsigned twice = 0; twice <= 1; ++twice) {
            size_t n = twice ? 600 : 300;
            char *atoms = NULL, *commands = NULL;
            size_t length = 0;
            FILE *out = open_memstream(&atoms, &length);
            assert(out);
            for (size_t i = 0; i < n; ++i) fprintf(out, "(note %zu) ", i);
            fputs("(fact a) (fact b)\n", out);
            fclose(out);
            out = open_memstream(&commands, &length);
            assert(out);
            for (size_t i = 0; i < 50; ++i)
                fprintf(out, "(fire join a b)\n(query facts)\n(fire add %zu)\n(fire turn %zu c)\n(fire use %zu)\n(fire join a b)\n", i, i, i);
            fclose(out);
            Store end;
            free(run_text(commands, atoms, NUMBERS | stable, 0, false, &end, NULL, NULL));
            imports[stable][twice] = end.imports;
            free(atoms);
            free(commands);
        }
    /* Twice the atoms cost each command twice as much when the store is read
     * afresh, and next to nothing when it tells its changes. */
    printf("atoms imported by 300 commands on 300 and 600: afresh %zu %zu, kept %zu %zu\n",
           imports[0][0], imports[0][1], imports[1][0], imports[1][1]);
    assert(3 * imports[0][1] > 5 * imports[0][0]);
    assert(imports[1][0] < 3 * (300 + 300) && imports[1][1] < 3 * (600 + 300));
}

int main(void) {
    check_sequences();
    check_sessions();
    check_changes();
    check_growth();
    puts("PASS: commands start from what their store holds");
    return 0;
}
