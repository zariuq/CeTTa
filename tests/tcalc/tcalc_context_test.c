#include "tcalc_context.h"
#include "tcalc_collection.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const TcTerm *atoms;
    size_t count, imports;
    uint64_t revision;
} ReadSource;

static size_t read_size(void *store) { return ((ReadSource *)store)->count; }
static uint64_t read_revision(void *store) { return ((ReadSource *)store)->revision; }
static TcStoreStatus read_import(void *store, TcDecideScope *scope, TcTerms *terms,
                                 TcOccurrence occurrence, TcTerm *out) {
    (void)scope;
    (void)terms;
    ReadSource *source = store;
    assert(occurrence < source->count);
    ++source->imports;
    *out = source->atoms[occurrence];
    return TC_STORE_READY;
}

static void check_judgment_slices(void) {
    const char *text =
        "(native-binder lam)\n"
        "(Stored (outer. (outer. (Box outer))))\n"
        "(Stored (outer. (inner. (Box outer))))\n"
        "Anchor\n"
        "(mode unbox (in $box) (out $value))\n"
        "(mode picked (in) (out $value))\n"
        "(infer unbox (read Anchor) --- (unbox (Box $value) $value))\n"
        "(infer pick\n"
        "  (read (Stored (a. (b. (Box ($body a b))))))\n"
        "  (fresh $left (fresh $right\n"
        "    (unbox (Box ($body $left $right)) ($reply $left $right))))\n"
        "  --- (picked (x. (y. ($reply y x)))))\n"
        "(query picked)\n";
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program && declarations.judgments);
    ReadSource source = {0};
    source.atoms = tc_program_atoms(program, &source.count);
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import}, .size = read_size, .revision = read_revision};
    TcInterpretation how = {.budget = 100000};

    char *whole = NULL;
    size_t width = 0;
    FILE *out = open_memstream(&whole, &width);
    assert(out && tc_judgments_run_on(declarations.judgments, program, &how, &host, out, stderr) == 0);
    assert(fclose(out) == 0);
    assert(strstr(whole, "(answer picked (arguments (lam (lam ^1)))") &&
           strstr(whole, "(answer picked (arguments (lam (lam ^0)))"));
    size_t imports = source.imports;
    const size_t quanta[] = {1, 2, 7};
    size_t expected_work = 0;
    for (size_t q = 0; q < sizeof(quanta) / sizeof(*quanta); ++q) {
        source.imports = 0;
        TcJudgmentRead *cursor = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
        assert(cursor);
        size_t used, work = 0;
        assert(tc_judgment_read_advance(cursor, 0, &used) == TC_JUDGMENT_READ_PAUSED);
        assert(used == 0 && source.imports == 0);
        TcJudgmentReadStatus status;
        do {
            status = tc_judgment_read_advance(cursor, quanta[q], &used);
            work += used;
        } while (status == TC_JUDGMENT_READ_PAUSED);
        assert(status == TC_JUDGMENT_READ_FINISHED && source.imports == imports);
        if (!q) expected_work = work;
        assert(work > 0 && work == expected_work);
        char *sliced = NULL;
        size_t length = 0;
        out = open_memstream(&sliced, &length);
        assert(out && tc_judgment_read_print(cursor, out));
        assert(!tc_judgment_read_print(cursor, out) && fclose(out) == 0);
        assert(length == width && memcmp(whole, sliced, width) == 0);
        free(sliced);
        tc_judgment_read_close(cursor);
    }

    source.imports = 0;
    TcJudgmentRead *cursor = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
    assert(cursor);
    /* Finish the outer read and start a read in an opened child scope. */
    while (source.imports <= source.count)
        assert(tc_judgment_read_advance(cursor, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
    imports = source.imports;
    ++source.revision;
    size_t used;
    assert(tc_judgment_read_advance(cursor, 7, &used) == TC_JUDGMENT_READ_INVALIDATED);
    assert(used == 0 && source.imports == imports);
    assert(tc_judgment_read_advance(cursor, 7, &used) == TC_JUDGMENT_READ_INVALIDATED);
    assert(used == 0 && source.imports == imports);
    char *stale = NULL;
    size_t length = 0;
    out = open_memstream(&stale, &length);
    assert(out && tc_judgment_read_print(cursor, out) && fclose(out) == 0);
    assert(strcmp(stale, "(queried picked stale)\n") == 0);
    free(stale);
    tc_judgment_read_close(cursor);

    cursor = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
    assert(cursor && tc_judgment_read_advance(cursor, SIZE_MAX, NULL) == TC_JUDGMENT_READ_FINISHED);
    /* The source can change between completion and the first observation. */
    ++source.revision;
    assert(tc_judgment_read_advance(cursor, 1, &used) == TC_JUDGMENT_READ_INVALIDATED && used == 0);
    stale = NULL;
    out = open_memstream(&stale, &length);
    assert(out && tc_judgment_read_print(cursor, out) && fclose(out) == 0);
    assert(strcmp(stale, "(queried picked stale)\n") == 0);
    free(stale);
    tc_judgment_read_close(cursor);
    free(whole);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_judgment_slice_with_lemma(void) {
    const char *text =
        "(result-sort Zero Nat)\n"
        "(result-sort One Nat)\n"
        "(telescope Tag (Pi Nat (n. (result (Tagged n)))))\n"
        "(mode certified (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))\n"
        "(mode exhibit (in 0) (out 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))\n"
        "(infer Seed --- (certified (Zero) (Tag (Zero))))\n"
        "(Anchor)\n"
        "(infer Use (read (Anchor)) (by Ground (arguments) (certified (Zero) (Tag (Zero))))\n"
        "  --- (exhibit (Zero) (Tag (Zero))))\n"
        "(infer Wrong (read (Anchor)) (by Ground (arguments) (certified (Zero) (Tag (Zero))))\n"
        "  --- (exhibit (Zero) (Tag (One))))\n"
        "(lemma Ground (context) (derivation\n"
        "  (inference (sequent 0 (arguments Zero (Tag Zero)) (context)) 0\n"
        "    (fresh 0 0) (parents) (reads) (members))))\n"
        "(derive exhibit (Zero))\n";
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program && declarations.judgments);
    ReadSource source = {0};
    source.atoms = tc_program_atoms(program, &source.count);
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import}, .size = read_size, .revision = read_revision};
    TcInterpretation how = {.budget = 100000};
    char *whole = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&whole, &length);
    assert(out && tc_judgments_run_on(declarations.judgments, program, &how, &host, out, stderr) == 0);
    assert(fclose(out) == 0);
    const char *admitted = "(lemma Ground checked)\n";
    assert(strncmp(whole, admitted, strlen(admitted)) == 0);
    assert(strstr(whole, "(answer exhibit (arguments (Tag Zero)) (evidence 2))"));
    assert(!strstr(whole, "(answer exhibit (arguments (Tag One))"));

    TcJudgmentRead *cursor = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
    assert(cursor && tc_judgment_read_advance(cursor, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
    assert(tc_judgment_read_advance(cursor, SIZE_MAX, NULL) == TC_JUDGMENT_READ_FINISHED);
    char *sliced = NULL;
    out = open_memstream(&sliced, &length);
    assert(out && tc_judgment_read_print(cursor, out) && fclose(out) == 0);
    assert(strcmp(whole + strlen(admitted), sliced) == 0);
    free(sliced);
    free(whole);
    tc_judgment_read_close(cursor);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

/* The inner rule hides its witness. An ill-sorted guess for it must not
 * displace a later valid derivation of the same nullary judgment. */
static void check_suggested_values(void) {
    const char *text =
        "(telescope One (result Point))\n"
        "(telescope True (result Bool))\n"
        "(mode any (in $x) (out) (sorts Point))\n"
        "(mode through (in) (out) (sorts))\n"
        "(mode goal (in) (out) (sorts))\n"
        "(infer All --- (any $x))\n"
        "(infer Hide (any $x) --- (through))\n"
        "(infer Wrap (through) --- (goal))\n"
        "(derive (goal) (suggest True One))\n"
        "(derive (goal) (suggest One True))\n"
        "(derive (goal) (suggest True))\n"
        "(Seed One)\n"
        "(mode seen (in $x) (out) (sorts Point))\n"
        "(mode found (in) (out) (sorts))\n"
        "(infer Get (read (Seed $x)) --- (seen $x))\n"
        "(infer Find (seen $x) --- (found))\n"
        "(derive (found) (suggest True One))\n";
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program && declarations.judgments);
    ReadSource source = {0};
    source.atoms = tc_program_atoms(program, &source.count);
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import}, .size = read_size, .revision = read_revision};
    TcInterpretation how = {.budget = 100000};
    char *batch = NULL, *parts = NULL;
    size_t width = 0;
    FILE *out = open_memstream(&batch, &width);
    assert(out && tc_judgments_run_on(declarations.judgments, program, &how, NULL, out, stderr) == 0);
    assert(fclose(out) == 0);
    const char *second = strstr(batch + 1, "(answer goal ");
    assert(second && strncmp(batch, second, (size_t)(second - batch)) == 0);
    /* A bad hint is not an exhaustive domain. The signature itself
     * supplies One after the third query's single ill-sorted proposal. */
    const char *third = strstr(second + 1, "(answer goal ");
    assert(third && strstr(third, "(queried goal answered)") && strstr(third, "(queried found answered)"));
    assert(!strstr(batch, "(queried goal undecided)") && !strstr(batch, "(queried goal incomplete)"));
    assert(strstr(batch, "(arguments One)") && !strstr(batch, "(arguments True)"));
    out = open_memstream(&parts, &width);
    assert(out);
    for (size_t i = 0; i < 4; ++i) {
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, i);
        assert(read);
        TcJudgmentReadStatus state;
        do { state = tc_judgment_read_advance(read, 1, NULL); } while (state == TC_JUDGMENT_READ_PAUSED);
        assert(state == TC_JUDGMENT_READ_FINISHED && tc_judgment_read_print(read, out));
        tc_judgment_read_close(read);
    }
    assert(fclose(out) == 0 && strcmp(batch, parts) == 0);
    free(parts);
    free(batch);
    TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 3);
    assert(read && tc_judgment_read_advance(read, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
    ++source.revision;
    assert(tc_judgment_read_advance(read, 1, NULL) == TC_JUDGMENT_READ_INVALIDATED);
    tc_judgment_read_close(read);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_judgment_formation(void) {
    const char *text =
        "(telescope Zero (result Nat))\n"
        "(telescope One (result Nat))\n"
        "(telescope Tag (Pi Nat (n. (result (Tagged n)))))\n"
        "(mode has (in 1) (out 0) (telescope (Pi Nat (n. (Pi (Tagged n) (x. (result Claim)))))))\n"
        "(form-judgment (has Zero (Tag Zero)))\n"
        "(form-judgment (has Zero (Tag One)))\n"
        "(derive (has Zero (Tag Zero)))\n";
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program && declarations.judgments);
    ReadSource source = {0};
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import}, .size = read_size, .revision = read_revision};
    TcInterpretation how = {.budget = 100000};
    char *whole = NULL;
    size_t width = 0;
    FILE *out = open_memstream(&whole, &width);
    assert(out && tc_judgments_run_on(declarations.judgments, program, &how, &host, out, stderr) == 0);
    assert(fclose(out) == 0);
    assert(strcmp(whole, "(formed-judgment (has Zero (Tag Zero)))\n"
                         "(queried has refused)\n(queried has refused)\n") == 0);

    char *parts = NULL;
    out = open_memstream(&parts, &width);
    assert(out);
    for (size_t i = 0; i < 3; ++i) {
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, i);
        assert(read && tc_judgment_read_advance(read, SIZE_MAX, NULL) == TC_JUDGMENT_READ_FINISHED);
        assert(tc_judgment_read_print(read, out));
        tc_judgment_read_close(read);
    }
    assert(fclose(out) == 0 && strcmp(whole, parts) == 0);
    free(whole);
    free(parts);
    TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
    ++source.revision;
    assert(read && tc_judgment_read_advance(read, 1, NULL) == TC_JUDGMENT_READ_INVALIDATED);
    parts = NULL;
    out = open_memstream(&parts, &width);
    assert(out && tc_judgment_read_print(read, out));
    assert(fclose(out) == 0 && strcmp(parts, "(queried has stale)\n") == 0);
    free(parts);
    tc_judgment_read_close(read);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_collection(const char *text) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program);
    size_t count;
    const TcTerm *inputs = tc_program_atoms(program, &count);
    assert(count > 0);
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = 100000};
    TcOutcomes *moves = tc_successors(program, &step, inputs, 1);
    assert(moves && tc_outcomes_finished(moves));
    assert(tc_outcomes_count(moves) == count - 1);
    const ProgramView no_laws = {0};
    for (size_t i = 1; i < count; ++i) {
        uint64_t remaining = step.budget;
        TcTerm value;
        assert(tc_normalize_value(terms, inputs[i], false, &no_laws, &value, &remaining) == TC_DECIDED_ADMITTED);
        bool seen = false;
        for (size_t j = 0; j < tc_outcomes_count(moves); ++j) {
            size_t n;
            const TcTerm *result = tc_outcome_atoms(moves, j, &n);
            assert(n == 1);
            if (result[0] == value) seen = true;
        }
        if (!seen) {
            tc_print(terms, value, stderr);
            fputc('\n', stderr);
        }
        assert(seen);
    }
    tc_outcomes_free(moves);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_refused(const char *text, const char *reason) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(!program && strstr(error.message, reason));
    tc_terms_free(terms);
}

int main(void) {
    check_suggested_values();
    check_judgment_slice_with_lemma();
    check_judgment_formation();
    check_judgment_slices();
    const char *source =
        "(native-binder lam)\n"
        "(context Lam 0 body)\n"
        "(context Pair each)\n"
        "(rewrite Beta (App (Lam (a. (@apply $body a))) $arg) ~> (@apply $body $arg))\n"
        "(Lam (x. (App (Lam (y. (Lam (z. (Pair y x))))) x)))\n"
        "(Lam (a. (Lam (b. (Pair a a)))))\n"
        "(App (Lam (z. z)) Goal)\n"
        "Goal\n"
        "(Quote (App (Lam (z. z)) Goal))\n"
        "(Pair (App (Lam (z. z)) Left) (App (Lam (z. z)) Right))\n"
        "(Pair (x. (App (Lam (y. y)) x)) Inert)\n";
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcSyntaxError error = {0};
    TcDeclarations declarations;
    TcProgram *program = tc_read_program(terms, source, strlen(source), &declarations, &error);
    assert(program);
    size_t count;
    const TcTerm *atoms = tc_program_atoms(program, &count);
    assert(count == 7 && tc_program_rules(program) == 1);
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = 100000};
    uint64_t remaining = step.budget;
    TcTerm result = 0;
    const uint32_t under_binder[] = {0, 0};
    assert(tc_contract_at(program, 0, &step, atoms[0], under_binder, 2, &result, &remaining) == TC_DECIDED_ADMITTED);
    assert(result == atoms[1]);
    assert(tc_contract_at(program, 0, &step, atoms[2], NULL, 0, &result, &remaining) == TC_DECIDED_ADMITTED);
    assert(result == atoms[3]);
    const uint32_t missing[] = {0, 1};
    assert(tc_contract_at(program, 0, &step, atoms[0], missing, 2, &result, &remaining) == TC_DECIDED_DECLINED);
    assert(result == 0);
    remaining = 1;
    assert(tc_contract_at(program, 0, &step, atoms[0], under_binder, 2, &result, &remaining) == TC_DECIDED_INTERRUPTED);
    assert(result == 0);
    TcOutcomes *moves = tc_successors(program, &step, &atoms[0], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 1);
    size_t produced;
    const TcTerm *next = tc_outcome_atoms(moves, 0, &produced);
    assert(produced == 1 && next[0] == atoms[1]);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[4], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 0);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[5], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 2);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[6], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 0);
    tc_outcomes_free(moves);
    tc_program_free(program);
    tc_terms_free(terms);

    check_collection(
        "(rewrite Pick (bag (Box (bag (Actor $x) (@rest $inner))) (Target $x) (@rest $outer))\n"
        "   ~> (bag (Took $x $inner) (@rest $outer)))\n"
        "(bag (Box (bag (Actor A) Mid (Actor B))) (Target A) Out (Target B))\n"
        "(bag (Took A (bag Mid (Actor B))) Out (Target B))\n"
        "(bag (Took B (bag (Actor A) Mid)) (Target A) Out)\n");
    check_collection(
        "(rewrite Cover (set $x $x (@rest $residual)) ~> (Observed $residual))\n"
        "(set A A)\n"
        "(Observed (set))\n"
        "(Observed (set A))\n");
    check_collection(
        "(rewrite NeedTwo (bag $x $x (@rest $residual)) ~> (Observed $residual))\n"
        "(bag A)\n");
    check_collection(
        "(rewrite Duplicate (Input $x) ~> (set $x $x))\n"
        "(Input A)\n"
        "(set A)\n");
    check_collection(
        "(rewrite Rotate (vec $first (@rest $tail)) ~> (vec (@rest $tail) $first))\n"
        "(vec A B C)\n"
        "(vec B C A)\n");
    check_collection(
        "(native-binder lam)\n"
        "(context Lam 0 body)\n"
        "(rewrite Communicate (bag (Send $x $y) (Receive $x (z. (@apply $body z))) (@rest $other))\n"
        "   ~> (bag (@apply $body $y) (@rest $other)))\n"
        "(Lam (x. (bag (Send x x) Untouched (Receive x (y. (Lam (z. (Pair x y))))))))\n"
        "(Lam (x. (bag Untouched (Lam (z. (Pair x x))))))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Split (Wrap (bag $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A (bag Zero B)))\n"
        "(Done (bag A B))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Split (Wrap (bag Zero $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A B))\n"
        "(Done (bag A B))\n");
    check_collection(
        "(rewrite Split (Wrap (bag $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A Zero B))\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(rewrite Split (Wrap (vec $parts X)) ~> (Done $parts))\n"
        "(Wrap (vec A (vec Zero B) X))\n"
        "(Done (vec A B))\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(rewrite Split (Wrap (vec $parts X)) ~> (Done $parts))\n"
        "(Wrap (vec A X B))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(context bag each)\n"
        "(rewrite Join (bag A B) ~> D)\n"
        "(bag A B C)\n"
        "(bag C D)\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Join (bag A B) ~> D)\n"
        "(bag A B C)\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(context vec each)\n"
        "(rewrite Join (vec A B) ~> D)\n"
        "(vec Before A B After)\n"
        "(vec Before D After)\n");
    check_collection(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(rewrite Agree (Pair $n $n) ~> Equal)\n"
        "(Pair (Quote (Drop A)) A)\n"
        "Equal\n");
    check_collection(
        "(equation Reflect $n = (Quote (Drop $n)))\n"
        "(rewrite Agree (Pair $n $n) ~> Equal)\n"
        "(Pair (Drop (Quote A)) A)\n");
    check_refused(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(rewrite Look (Quote $p) ~> (Found $p))\n",
        "inspects its erased constructor");
    check_refused(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(context Quote 0)\n",
        "inspects its erased constructor");
    check_collection(
        "(collection ProcSet set (sort ProcSet))\n"
        "(collection GuardSet set (sort GuardSet))\n"
        "(collection (HashSet Proc) set (sort (HashSet Proc)))\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Comm (Par (Send $x) (Recv $x) (@rest $r)) ~> (Done $r))\n"
        "(Par (Choice ((HashBag Guard) Alone)) (Send N) (Recv N))\n"
        "(Done ((HashBag Proc) (Choice ((HashBag Guard) Alone))))\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "((HashBag Guard) Alone)\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Splice (Input $r) ~> (Par (@rest $r)))\n"
        "(Input ((HashBag Guard) Alone))\n");
    check_refused(
        "(collection (HashSet Proc) set (sort (HashSet Proc)))\n"
        "(collection Par bag flatten (unit Zero) (rest (HashSet Proc)) (sort Proc))\n",
        "a plain remainder carrier of the same kind");
    check_collection(
        "(result-sort GuardLeaf Guard)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(GuardLeaf)\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "((Free Guard) g)\n");
    check_collection(
        "(native-binder lam)\n"
        "(result-sort Binder Scope)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(context Binder 0 (body Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(Binder (x. x))\n"
        "(Binder (x. (Found x)))\n");
    check_collection(
        "(native-binder lam)\n"
        "(result-sort Binder Scope)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(context Binder 0 (body Guard))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(Binder (x. x))\n");
    return 0;
}
