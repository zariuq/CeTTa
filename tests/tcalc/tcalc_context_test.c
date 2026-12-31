#include "tcalc_context.h"
#include "tcalc_binder.h"
#include "tcalc_derivation.h"
#include "tcalc_functional.h"
#include "tcalc_formation.h"
#include "tcalc_collection.h"
#include "tcalc_syntax.h"
#include "tcalc_pool.h"
#include "tcalc_scoped.h"
#include "tcalc_solver.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const TcTerm *atoms;
    size_t count, imports;
    uint64_t revision;
    bool edit_on_import;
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
    if (source->edit_on_import) ++source->revision;
    *out = source->atoms[occurrence];
    return TC_STORE_READY;
}

/* Each proof cites the ordinal in the complete entry order. The three
 * copies before the first hit consume three work units even on a reread. */
static uint64_t read_copies(void *store, TcOccurrence at) {
    (void)store;
    return at == 0 ? 3 : at == 2 ? 2 : 1;
}

static void check_read_ordinals(void) {
    const char *text =
        "(Noise a) (Noise b) (Seed A) (Noise c) (Seed B)\n"
        "(mode ask (in) (out $x))\n"
        "(infer one (read (Seed $x)) --- (ask $x))\n"
        "(infer two (read (Seed $x)) --- (ask $x))\n"
        "(query ask)\n";
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program && declarations.judgments);
    ReadSource source = {0};
    source.atoms = tc_program_atoms(program, &source.count);
    assert(source.count == 5);
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import, .copies = read_copies},
        .size = read_size, .revision = read_revision};
    TcInterpretation how = {.budget = 100};
    const size_t quanta[] = {1, 2, 7, SIZE_MAX};
    size_t normal_work = 0;
    for (unsigned route = 0; route <= 1; ++route) {
        host.stable_imports = route;
        for (size_t q = 0; q < sizeof(quanta) / sizeof(*quanta); ++q) {
            source.imports = 0;
            TcJudgmentRead *cursor = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
            assert(cursor);
            TcJudgmentResult result;
            assert(!tc_judgment_read_result(cursor, &result));
            TcJudgmentReadStatus state;
            size_t total = 0, used;
            do {
                state = tc_judgment_read_advance(cursor, quanta[q], &used);
                total += used;
                assert(total <= how.budget);
            } while (state == TC_JUDGMENT_READ_PAUSED);
            assert(state == TC_JUDGMENT_READ_FINISHED && tc_judgment_read_result(cursor, &result));
            assert(result.verdict == TC_JUDGMENT_ANSWERED && result.answers == 2 && result.evidence == 6);
            const TcOccurrence expected[] = {5, 6, 8, 5, 6, 8};
            for (size_t i = 0; i < result.evidence; ++i) {
                TcJudgmentEvidence proof;
                assert(tc_judgment_read_evidence(cursor, i + 1, &proof));
                assert(proof.read_count == 1 && proof.reads[0] == expected[i]);
            }
            TcJudgmentAnswer first, second;
            assert(tc_judgment_read_answer(cursor, 0, &first) && first.evidence == 1);
            assert(tc_judgment_read_answer(cursor, 1, &second) && second.evidence == 3);
            assert(tc_item(terms, first.arguments, 1) == tc_symbol(terms, "A", 1));
            assert(tc_item(terms, second.arguments, 1) == tc_symbol(terms, "B", 1));
            if (!normal_work) normal_work = total;
            assert(total == normal_work && source.imports == (route ? 5u : 10u));
            ++source.revision;
            assert(!tc_judgment_read_answer(cursor, 1, &second));
            assert(tc_judgment_read_advance(cursor, 99, &used) == TC_JUDGMENT_READ_INVALIDATED && used == 0);
            tc_judgment_read_close(cursor);
        }
    }
    /* An edit inside an import ends even a single unbounded offer at
     * exactly the same frontier as a sequence of one-turn offers. */
    source.edit_on_import = true;
    size_t frontier = 0;
    for (size_t q = 0; q < sizeof(quanta) / sizeof(*quanta); ++q) {
        source.imports = 0;
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
        assert(read);
        size_t total = 0, used;
        TcJudgmentReadStatus state;
        do {
            state = tc_judgment_read_advance(read, quanta[q], &used);
            total += used;
        } while (state == TC_JUDGMENT_READ_PAUSED);
        if (!q) frontier = total;
        assert(state == TC_JUDGMENT_READ_INVALIDATED && total == frontier && source.imports == 1);
        assert(tc_judgment_read_advance(read, SIZE_MAX, &used) == state && used == 0);
        assert(!tc_judgment_read_result(read, &(TcJudgmentResult){0}));
        tc_judgment_read_close(read);
    }
    source.edit_on_import = false;
    for (size_t cut = 0; cut <= normal_work; ++cut) {
        how.budget = cut;
        TcJudgmentResult plain = {0};
        size_t plain_work = 0;
        for (unsigned route = 0; route <= 1; ++route) {
            host.stable_imports = route;
            TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
            size_t used;
            assert(read && tc_judgment_read_advance(read, SIZE_MAX, &used) == TC_JUDGMENT_READ_FINISHED);
            TcJudgmentResult result;
            assert(tc_judgment_read_result(read, &result));
            assert(used <= cut);
            assert(result.verdict == (cut < normal_work ? TC_JUDGMENT_INCOMPLETE : TC_JUDGMENT_ANSWERED));
            if (!route) { plain = result; plain_work = used; }
            assert(plain_work == used && plain.answers == result.answers && plain.evidence == result.evidence);
            tc_judgment_read_close(read);
        }
    }
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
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
    assert(strstr(whole, "(answer picked (arguments (x. (y. x)))") &&
           strstr(whole, "(answer picked (arguments (x. (y. y)))"));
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

/* A rank is an address. Asking for an incompatible sort must neither
 * allocate that application nor remove its address from future uses. */
static bool allocated(const TcTerms *terms, size_t start, TcTerm head, TcTerm first) {
    for (size_t i = start; i < terms->nodes; ++i) {
        TcTerm node = (TcTerm)i;
        if (tc_kind(terms, node) == TC_EXPRESSION && tc_length(terms, node) >= 2 &&
            tc_item(terms, node, 0) == head && tc_item(terms, node, 1) == first) return true;
    }
    return false;
}

static void check_dependent_generation(void) {
    const char *text =
        "(telescope A (result Point))\n"
        "(telescope B (result Point))\n"
        "(telescope Tag (Pi Point (x. (result (Tagged x)))))\n"
        "(telescope Check (Pi Point (x. (Pi (Tagged x) (t. (result Fact))))))\n";
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program);
    ProgramView view = tc_program_view(program);
    TcTerm a = tc_symbol(terms, "A", 1), b = tc_symbol(terms, "B", 1);
    TcTerm tag = tc_symbol(terms, "Tag", 3), check = tc_symbol(terms, "Check", 5);
    TcTerm fact = tc_symbol(terms, "Fact", 4), point = tc_symbol(terms, "Point", 5);
    const TcConstructor *op = tc_constructor(&view, check);
    assert(op && op->dependent);
    TcTerm first, after_a, after_b, unknown, missing = 0;
    uint64_t work = 100000;
    assert(tc_telescope_domain(terms, op->type, NULL, 0, &first, &work) == TC_DECIDED_ADMITTED);
    assert(tc_telescope_domain(terms, op->type, &a, 1, &after_a, &work) == TC_DECIDED_ADMITTED);
    assert(tc_telescope_domain(terms, op->type, &b, 1, &after_b, &work) == TC_DECIDED_ADMITTED);
    assert(tc_telescope_domain(terms, op->type, &missing, 1, &unknown, &work) == TC_DECIDED_ADMITTED);
    assert(first == point && after_a != after_b && !unknown);
    TcTermSupply *bank = NULL;
    TcTerm value;
    size_t before = terms->nodes;
    /* Ranks 0 and 1 are A and B. Rank 2 is a variable, rank 3 is Tag(A).
     * Each round adds an index, Tag, Check, lambda and application. */
    assert(tc_term_at(terms, &view, &bank, 3, after_b, false, &value, &work) == TC_DECIDED_DECLINED);
    assert(!value && !allocated(terms, before, tag, a));
    /* The tuple with ranks (1,3) has diagonal rank 11. Its second
     * operand would need Tagged(B). The tuple at 10 has ranks (0,3). */
    assert(tc_term_at(terms, &view, &bank, 4 + 5 * 11, fact, false, &value, &work) == TC_DECIDED_DECLINED);
    assert(!value && !allocated(terms, before, tag, a) && !allocated(terms, before, check, b));
    assert(tc_term_at(terms, &view, &bank, 4 + 5 * 10, fact, false, &value, &work) == TC_DECIDED_ADMITTED);
    assert(allocated(terms, before, tag, a) && tc_item(terms, value, 0) == check);
    assert(tc_formed_at(terms, &view, value, fact, &work) == TC_DECIDED_ADMITTED);
    TcTerm child = tc_item(terms, value, 2);
    assert(tc_term_at(terms, &view, &bank, 3, after_a, false, &value, &work) == TC_DECIDED_ADMITTED);
    assert(value == child && tc_item(terms, child, 1) == a);
    assert(tc_term_at(terms, &view, &bank, 3, after_b, false, &value, &work) == TC_DECIDED_DECLINED);
    assert(!value);
    /* A constant abstraction can produce a point when opened on a caller's name. */
    assert(tc_term_at(terms, &view, &bank, 5, point, false, &value, &work) == TC_DECIDED_DECLINED);
    assert(tc_term_at(terms, &view, &bank, 5, point, true, &value, &work) == TC_DECIDED_ADMITTED);
    assert(tc_binder_tag(terms, value) == TC_BINDER_LAMBDA);

    /* Forget the expected sort and independently check each closed
     * expression. Every well-formed one must be at its original rank,
     * regardless of the order in which the domains were requested. */
    TcTermSupply *syntax = NULL;
    TcTerm function = tc_expression(terms, (TcTerm[]){tc_symbol(terms, "Arrow", 5),point,point}, 3);
    const TcTerm domains[] = {after_b, fact, point, after_a, function};
    unsigned hits[5] = {0};
    work = 1000000;
    for (size_t rank = 0; rank < 128; ++rank) {
        TcTerm raw;
        TcDecision got = tc_term_at(terms, &view, &syntax, rank, 0, false, &raw, &work);
        assert(got == TC_DECIDED_ADMITTED || got == TC_DECIDED_DECLINED);
        for (size_t i = 0; i < sizeof(domains) / sizeof(*domains); ++i) {
            TcDecision typed = tc_term_at(terms, &view, &bank, rank, domains[i], false, &value, &work);
            assert(typed == TC_DECIDED_ADMITTED || typed == TC_DECIDED_DECLINED);
            if (typed == TC_DECIDED_ADMITTED) assert(got == typed && value == raw);
            if (got == TC_DECIDED_ADMITTED &&
                tc_formed_at(terms, &view, raw, domains[i], &work) == TC_DECIDED_ADMITTED) {
                ++hits[i];
                assert(typed == TC_DECIDED_ADMITTED && value == raw);
            }
        }
    }
    for (size_t i = 0; i < sizeof(hits) / sizeof(*hits); ++i) assert(hits[i]);
    tc_term_supply_free(syntax);
    tc_term_supply_free(bank);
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

/* A collection gives the numbers of dead terms to new ones. The solver of
 * rewrite steps stays with the table, and a reading of judgments can outlive
 * a collection. Neither may answer from a term that it read before. */
static TcTerm pair_of(TcTerms *terms, const char *head, TcTerm first, TcTerm second) {
    TcTerm items[] = {tc_symbol(terms, head, strlen(head)), first, second};
    return tc_expression(terms, items, second ? 3 : 2);
}

static void check_recycled_terms(void) {
    TcTerms *terms = tc_terms_new();
    tr_ctx *judgments = tr_ctx_on_heads(terms);
    uint32_t known = tr_symbol(judgments, "First", 1);
    size_t extent = 0;
    for (int round = 0; round < 6; ++round) {
        /* An odd round makes other terms in the same order as an even one, behind one more. */
        bool odd = round % 2;
        if (odd) tc_symbol(terms, "z", 1);
        const char *name = odd ? "Second" : "First";
        TcTerm a = tc_symbol(terms, "a", 1), b = tc_symbol(terms, "b", 1);
        TcTerm x = odd ? b : a, y = odd ? a : b;
        TcTerm stated = pair_of(terms, name, x, 0);
        TcTerm pair = pair_of(terms, TR_TUPLE, stated, y);
        TcTerm choice = tc_integer(terms, odd);
        choice = tc_binding_form(terms, TC_BINDER_INDEX, &choice, 1);
        choice = tc_binding_form(terms, TC_BINDER_LAMBDA, &choice, 1);
        TcTerm call[] = {tc_binding_form(terms, TC_BINDER_LAMBDA, &choice, 1), a, b};
        TcTerm chosen = 0, chooses = tc_binding_form(terms, TC_BINDER_APPLY, call, 3);

        tr_term read = tr_term_of(judgments, stated);
        assert(!strcmp(tr_symbol_name(judgments, tr_term_symbol(judgments, read)), name));
        assert(tr_term_arity(judgments, read) == 1 && tr_term_arg(judgments, read, 0) == x);
        read = tr_term_of(judgments, pair);
        assert(tr_term_arity(judgments, read) == 2);
        assert(tr_term_arg(judgments, read, 0) == stated && tr_term_arg(judgments, read, 1) == y);
        assert(tr_app(judgments, known, &x) == pair_of(terms, "First", x, 0));

        /* Each round has a tuple with more fields. Its name is written where the first of them is a symbol. */
        TcTerm fields[] = {tc_symbol(terms, TR_TUPLE, strlen(TR_TUPLE)), a, x, y, x, y, x, y, x};
        uint32_t width = (uint32_t)round + 2;
        TcTerm written = tc_expression(terms, fields, width + 1);
        fields[1] = stated;
        read = tr_term_of(judgments, tc_expression(terms, fields + 1, width));
        assert(tr_term_arity(judgments, read) == width);
        fields[1] = a;
        assert(tr_app(judgments, tr_term_symbol(judgments, read), fields + 1) == written);

        uint32_t total = 0;
        uint64_t fuel = 100000;
        assert(tc_scoped_request(terms, TC_SCOPED_NORMALIZE, chooses, 0, 0, &chosen, &total, &fuel) ==
               TC_SCOPED_ADMITTED);
        assert(chosen == y);

        /* The table uses the numbers again: it stops growing. */
        if (round < 2 && extent < tc_terms_extent(terms)) extent = tc_terms_extent(terms);
        assert(tc_terms_extent(terms) <= extent);
        assert(tc_terms_collect(terms, 1, NULL, 0));
    }
    tr_ctx_free(judgments);
    tc_terms_free(terms);
}

/* A walk over a term marks what it has met with its number, and after a collection the walks are counted from the
 * beginning. The first state is one atom, whose last mark is of the third walk. The atom that has its number afterwards is
 * the third of a state, and the third walk is the first that comes to it. */
static void check_marks_of_walks(void) {
    TcTerms *terms = tc_terms_new();
    for (int round = 0; round < 2; ++round) {
        const char *name = round ? "Third" : "Alone";
        TcTerm a = tc_symbol(terms, "a", 1);
        TcTerm state[] = {pair_of(terms, "First", a, 0), pair_of(terms, "Second", a, 0), pair_of(terms, name, tc_unknown(terms, 1), 0)};
        size_t first = round ? 0 : 2, count = 0, renamed = 0;
        TcTerm *key = tc_canonical_key(terms, state + first, 3 - first, TC_STORE_MULTISET, &count);
        assert(key && count == 3 - first);
        for (size_t i = 0; i < count; ++i) renamed += key[i] == pair_of(terms, name, tc_unknown(terms, 0), 0);
        assert(renamed == 1);
        free(key);
        assert(tc_terms_collect(terms, 1, NULL, 0));
    }
    tc_terms_free(terms);
}

/* An answer depends on the program and the question alone: not on earlier questions, not on
 * another program on the same table, not on a term that had the same number before. What earlier
 * questions found out can only save work, so with any budget a question comes at least as far as
 * it would alone. */
typedef struct { TcDecision status; TcTerm value; uint64_t work; } Reply;

static TcTerm read_term(TcTerms *terms, const char *text) {
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    char source[256];
    int length = snprintf(source, sizeof(source), "(native-binder lam) (term %s)", text);
    assert(length > 0 && (size_t)length < sizeof(source));
    TcProgram *program = tc_read_program(terms, source, (size_t)length, &declarations, &error);
    size_t count;
    const TcTerm *atom = tc_program_atoms(program, &count);
    assert(program && count == 1 && tc_length(terms, atom[0]) == 2);
    TcTerm term = tc_item(terms, atom[0], 1);
    tc_program_free(program);
    return term;
}

static TcProgram *read_theory(TcTerms *terms, const char *text) {
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program);
    return program;
}

/* The value under the laws of the program, or with a sort whether the term has it. */
static Reply answer(TcTerms *terms, const TcProgram *program, TcTerm term, TcTerm sort, uint64_t budget) {
    ProgramView view = tc_program_view(program);
    Reply reply = {0};
    uint64_t remaining = budget;
    reply.status = sort ? tc_formed_at(terms, &view, term, sort, &remaining) :
        tc_normalize_value(terms, term, false, &view, &reply.value, &remaining);
    reply.work = budget - remaining;
    return reply;
}

static bool same_answer(Reply a, Reply b) { return a.status == b.status && a.value == b.value; }

/* What a question with some budget says after other questions, beside what it says alone. */
static bool comes_as_far(Reply later, Reply alone) {
    return alone.status == TC_DECIDED_INTERRUPTED || (same_answer(later, alone) && later.work <= alone.work);
}

static bool are_equal(TcTerms *terms, const TcProgram *program, const char *left, const char *right) {
    Reply a = answer(terms, program, read_term(terms, left), 0, 100000);
    Reply b = answer(terms, program, read_term(terms, right), 0, 100000);
    assert(a.status == TC_DECIDED_ADMITTED && b.status == TC_DECIDED_ADMITTED);
    return a.value == b.value;
}

static bool has_sort(TcTerms *terms, const TcProgram *program, const char *term, const char *sort) {
    TcDecision status = answer(terms, program, read_term(terms, term), read_term(terms, sort), 100000).status;
    assert(status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED);
    return status == TC_DECIDED_ADMITTED;
}

/* Two programs with other laws for the same constructors. */
static const char *const two_theories[2] = {
    "(native-binder lam)\n"
    "(collection \"Bag\" bag (rest (HashBag \"S\")) (sort \"S\") flatten (unit (\"Nil\")))\n"
    "(result-sort \"Bag\" \"S\") (congruence \"Bag\" each \"S\")\n"
    "(result-sort \"Nil\" \"S\") (result-sort \"A\" \"S\") (result-sort \"B\" \"S\") (result-sort c \"S\")\n"
    "(result-sort \"Up\" \"S\") (congruence \"Up\" 0 \"S\")\n"
    "(result-sort \"Down\" \"S\") (congruence \"Down\" 0 \"S\")\n"
    "(result-sort \"Lam\" \"S\") (congruence \"Lam\" 0 (Arrow \"S\" \"S\") (body \"S\"))\n"
    "(result-sort \"Other\" \"S\") (congruence \"Other\" 0 (Arrow \"T\" \"S\") (body \"T\"))\n"
    "(equation \"Cancel\" (\"Up\" (\"Down\" $x)) = $x)\n"
    "(object-signature (Integer \"I\"))\n",
    "(native-binder lam)\n"
    "(collection \"Bag\" set (rest (HashSet \"S\")) (sort \"S\"))\n"
    "(result-sort \"Bag\" \"S\") (congruence \"Bag\" each \"S\")\n"
    "(result-sort \"Nil\" \"S\") (result-sort \"A\" \"T\") (result-sort \"B\" \"S\") (result-sort c \"S\")\n"
    "(result-sort \"Up\" \"S\") (congruence \"Up\" 0 \"T\")\n"
    "(result-sort \"Down\" \"T\") (congruence \"Down\" 0 \"T\")\n"
    "(result-sort \"Lam\" \"S\") (congruence \"Lam\" 0 (Arrow \"T\" \"S\") (body \"T\"))\n"
    "(object-signature)\n"};

/* The laws and the sorts that each of them declares, asked in turn on one table. */
static void check_two_programs(TcTerms *terms, TcProgram *const *program) {
    static const struct { const char *left, *right; bool equal[2]; } equations[] = {
        {"(\"Bag\" (\"B\") (\"Bag\" (\"A\") (\"Nil\")))", "(\"Bag\" (\"A\") (\"B\"))", {true, false}},
        {"(\"Bag\" (\"B\") (\"A\"))", "(\"Bag\" (\"A\") (\"B\"))", {true, true}},
        {"(\"Bag\" (\"A\") (\"B\") (\"A\"))", "(\"Bag\" (\"A\") (\"B\"))", {false, true}},
        {"(\"Up\" (\"Down\" (\"Bag\" (\"B\") (\"A\"))))", "(\"Bag\" (\"A\") (\"B\"))", {true, false}},
        {"(\"Lam\" (x. (\"Bag\" x (\"B\"))))", "(\"Lam\" (x. (\"Bag\" (\"B\") x)))", {true, true}},
        {"(\"Lam\" (x. (\"Up\" (\"Down\" x))))", "(\"Lam\" (x. x))", {true, false}},
        {"(\"More\" (\"B\") (\"A\"))", "(\"More\" (\"A\") (\"B\"))", {false, false}}};
    static const struct { const char *term, *sort; bool has[2]; } sorts[] = {
        {"(\"A\")", "\"S\"", {true, false}},
        {"(\"A\")", "\"T\"", {false, true}},
        {"(\"Up\" (\"A\"))", "\"S\"", {true, true}},
        {"(\"Up\" (\"B\"))", "\"S\"", {true, false}},
        {"(\"Bag\" (\"B\") (\"Up\" (\"A\")) (\"B\"))", "\"S\"", {true, true}},
        {"(\"Bag\" (\"B\") (\"A\"))", "\"S\"", {true, false}},
        {"(\"Lam\" (x. (\"Up\" x)))", "\"S\"", {true, true}},
        {"(\"Other\" (x. (\"Up\" x)))", "\"S\"", {false, false}},   /* the same body, of another variable */
        {"(\"Lam\" (x. x))", "\"S\"", {true, false}},
        {"(\"Up\" ((Free \"T\") \"n\"))", "\"S\"", {false, true}},
        {"(\"Late\" (\"A\"))", "\"S\"", {false, false}}};
    enum { EQUATIONS = sizeof(equations) / sizeof(*equations), SORTS = sizeof(sorts) / sizeof(*sorts) };
    for (int round = 0; round < 2; ++round)
        for (int which = 0; which < 2; ++which) {
            for (size_t i = 0; i < EQUATIONS; ++i)
                assert(are_equal(terms, program[which], equations[i].left, equations[i].right) == equations[i].equal[which]);
            for (size_t i = 0; i < SORTS; ++i)
                assert(has_sort(terms, program[which], sorts[i].term, sorts[i].sort) == sorts[i].has[which]);
        }

    /* Each question with each budget, to a program that was asked nothing and to one that was asked all. */
    for (int which = 0; which < 2; ++which)
        for (size_t i = 0; i < EQUATIONS + SORTS; ++i) {
            TcTerm term = read_term(terms, i < EQUATIONS ? equations[i].left : sorts[i - EQUATIONS].term);
            TcTerm sort = i < EQUATIONS ? 0 : read_term(terms, sorts[i - EQUATIONS].sort);
            TcProgram *unasked = read_theory(terms, two_theories[which]);
            Reply all = answer(terms, unasked, term, sort, 100000);
            tc_program_free(unasked);
            for (uint64_t budget = 0; budget <= all.work + 1; ++budget) {
                TcProgram *fresh = read_theory(terms, two_theories[which]);
                Reply alone = answer(terms, fresh, term, sort, budget), later = answer(terms, program[which], term, sort, budget);
                assert(alone.status == TC_DECIDED_INTERRUPTED || same_answer(alone, all));
                assert(later.status == TC_DECIDED_INTERRUPTED || same_answer(later, all));
                assert(comes_as_far(later, alone));
                assert(same_answer(answer(terms, fresh, term, sort, 100000), all));   /* after one that was cut off */
                tc_program_free(fresh);
            }
        }

    /* One question can leave the cancellation out and the next one apply it. */
    TcTerm raised = read_term(terms, "(\"Up\" (\"Down\" (\"A\")))"), value;
    for (int round = 0; round < 4; ++round) {
        ProgramView view = tc_program_view(program[0]);
        if (round % 2 == 0) view.cancellation.outer = view.cancellation.inner = 0;
        uint64_t remaining = 100000;
        assert(tc_normalize_value(terms, raised, false, &view, &value, &remaining) == TC_DECIDED_ADMITTED);
        assert(value == (round % 2 ? read_term(terms, "(\"A\")") : raised));
    }
}

/* What decides a sort besides the declarations is asked anew each time. */
static void check_sorts_of_names(TcTerms *terms, const TcProgram *program) {
    TcTerm zero = tc_integer(terms, 0), s = tc_string(terms, "S", 1), t = tc_string(terms, "T", 1);
    TcTerm up = tc_string(terms, "Up", 2), number = tc_string(terms, "I", 1);
    const struct { TcTerm name; bool declared; } names[] = {
        {tc_symbol(terms, "n", 1), false},
        {tc_symbol(terms, "c", 1), true},                      /* a scope can use the name of a constant */
        {tc_symbol(terms, "\0scoped-n", 9), false},            /* two forms of the names of opened binders */
        {tc_binding_form(terms, TC_BINDER_NAME, &zero, 1), false}};
    ProgramView view = tc_program_view(program);
    for (int round = 0; round < 2; ++round)
        for (size_t i = 0; i < sizeof(names) / sizeof(*names); ++i) {
            TcTerm raised = tc_expression(terms, (TcTerm[]){up, names[i].name}, 2);
            const struct { TcSortEntry entry; size_t count; bool has; } scopes[] = {
                {{names[i].name, s}, 1, true}, {{names[i].name, t}, 1, false}, {{0}, 0, names[i].declared}};
            for (size_t j = 0; j < sizeof(scopes) / sizeof(*scopes); ++j) {
                uint64_t remaining = 100000;
                TcDecision status = tc_formed_in(terms, &view, raised, s, (TcOpenScope){&scopes[j].entry, scopes[j].count},
                                                 &remaining);
                assert(status == (scopes[j].has ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED));
            }
        }

    /* A value that a search makes may use no free name of its own. */
    TcTerm free = read_term(terms, "(\"Up\" ((Free \"S\") \"n\"))");
    /* An applied abstraction is reported wherever it is. */
    TcTerm applied = read_term(terms, "(\"Up\" (@apply (x. (\"Up\" x)) (\"A\")))"), done = read_term(terms, "(\"Up\" (\"Up\" (\"A\")))");
    TcTerm digit = tc_integer(terms, 5);
    for (int round = 0; round < 2; ++round) {
        uint64_t remaining = 100000;
        assert(answer(terms, program, free, s, 100000).status == TC_DECIDED_ADMITTED);
        assert(tc_inhabitant_formed(terms, &view, free, s, (TcOpenScope){0}, &remaining) == TC_DECIDED_DECLINED);
        bool reduces;
        assert(tc_endpoint_formation(terms, &view, applied, s, (TcOpenScope){0}, &reduces, &remaining) == TC_DECIDED_ADMITTED);
        assert(reduces);
        assert(tc_endpoint_formation(terms, &view, done, s, (TcOpenScope){0}, &reduces, &remaining) == TC_DECIDED_ADMITTED);
        assert(!reduces);
        assert(answer(terms, program, digit, number, 100000).status == TC_DECIDED_ADMITTED);
        assert(answer(terms, program, digit, s, 100000).status == TC_DECIDED_DECLINED);
    }
}

/* A declaration speaks about terms that were asked before it, and about a thousand as about one. */
static void check_late_declarations(TcTerms *terms, TcProgram *const *program) {
    enum { MANY = 1000 };
    static TcTerm made[MANY];
    TcTerm s = tc_string(terms, "S", 1), up = tc_string(terms, "Up", 2), late = tc_string(terms, "Late", 4);
    TcTerm bag = tc_string(terms, "Bag", 3), more = tc_string(terms, "More", 4), not = tc_string(terms, "Not", 3);
    for (int i = 0; i < MANY; ++i) {   /* three of seven have a constructor that is declared */
        TcTerm count = tc_integer(terms, i), part = tc_expression(terms, (TcTerm[]){up, count}, 2);
        made[i] = tc_expression(terms, (TcTerm[]){i % 7 < 3 ? bag : not, part, count}, 3);
    }
    for (int i = 0; i < MANY; ++i)
        assert(answer(terms, program[0], made[i], s, 100000).status == TC_DECIDED_DECLINED);   /* no number has the sort */
    assert(!has_sort(terms, program[0], "(\"Late\" (\"A\"))", "\"S\""));
    assert(!are_equal(terms, program[0], "(\"More\" (\"B\") (\"A\"))", "(\"More\" (\"A\") (\"B\"))"));

    ProgramView view = tc_program_view(program[0]);
    TcConstructor constructor = *tc_constructor(&view, up);
    TcContextPort field = *tc_port(&view, up, 0, true);
    constructor.head = field.head = late;
    assert(tc_program_add_constructor(program[0], constructor) == TC_DECIDED_ADMITTED);
    assert(tc_program_add_context_port(program[0], field) == TC_DECIDED_ADMITTED);
    TcCollectionLaw law = *tc_collection_law(view.collection, view.collections, bag);
    law.head = more;
    assert(tc_program_add_collection_law(program[0], law) == TC_DECIDED_ADMITTED);
    assert(has_sort(terms, program[0], "(\"Late\" (\"A\"))", "\"S\""));
    assert(are_equal(terms, program[0], "(\"More\" (\"B\") (\"A\"))", "(\"More\" (\"A\") (\"B\"))"));
    assert(!has_sort(terms, program[1], "(\"Late\" (\"A\"))", "\"S\""));
    assert(!are_equal(terms, program[1], "(\"More\" (\"B\") (\"A\"))", "(\"More\" (\"A\") (\"B\"))"));

    TcTerm letter[] = {read_term(terms, "(\"A\")"), read_term(terms, "(\"C\")")};   /* C has no sort */
    for (int i = 0; i < MANY; ++i) {
        TcTerm term = letter[i % 7 < 3 ? 0 : 1];
        for (int bit = 0; bit < 10; ++bit) term = tc_expression(terms, (TcTerm[]){i >> bit & 1 ? up : late, term}, 2);
        made[i] = term;
    }
    for (int round = 0; round < 3; ++round) {
        for (int i = 0; i < MANY; ++i) {
            int at = round % 2 ? i : MANY - 1 - i;
            assert(answer(terms, program[0], made[at], s, 100000).status ==
                   (at % 7 < 3 ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED));
        }
        constructor.head = field.head = tc_symbol(terms, &"xyz"[round], 1);   /* another declaration */
        assert(tc_program_add_constructor(program[0], constructor) == TC_DECIDED_ADMITTED);
    }
}

/* A collection of the table gives the number of a term to another one. */
static void check_recycled_questions(TcTerms *terms, TcProgram *const *program) {
    TcTerm heads[] = {tc_string(terms, "A", 1), tc_string(terms, "B", 1), tc_string(terms, "C", 1),
                      tc_string(terms, "Up", 2), tc_string(terms, "Bag", 3)};
    TcTerm s = tc_string(terms, "S", 1), t = tc_string(terms, "T", 1), number[2] = {0};
    size_t pinned = tc_terms_extent(terms);
    for (int round = 0; round < 6; ++round) {
        bool odd = round % 2;
        TcTerm first = tc_expression(terms, &heads[odd ? 2 : 0], 1);   /* C has no sort */
        TcTerm second = tc_expression(terms, &heads[odd ? 0 : 1], 1);
        TcTerm raised = tc_expression(terms, (TcTerm[]){heads[3], first}, 2);
        TcTerm both = tc_expression(terms, (TcTerm[]){heads[4], second, second}, 3);
        TcTerm turned = tc_expression(terms, (TcTerm[]){heads[4], raised, second}, 3);
        assert(round < 2 || (number[odd] == turned && number[!odd] == turned));   /* it did */
        number[odd] = turned;
        assert(answer(terms, program[0], raised, s, 100000).status == (odd ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED));
        assert(answer(terms, program[1], second, s, 100000).status == (odd ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED));
        assert(answer(terms, program[1], second, t, 100000).status == (odd ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED));
        TcTerm swapped = tc_expression(terms, (TcTerm[]){heads[4], second, raised}, 3);
        assert(answer(terms, program[0], turned, 0, 100000).value == answer(terms, program[0], swapped, 0, 100000).value);
        assert(answer(terms, program[0], both, 0, 100000).value != answer(terms, program[0], second, 0, 100000).value);
        assert(tc_terms_collect(terms, pinned, NULL, 0));
    }
}

static void check_repeated_questions(void) {
    for (int marks = 0; marks < 2; ++marks)   /* a table can mark its binders by integers */
        for (int part = 0; part < 2; ++part) {
            TcTerms *terms = tc_terms_new();
            terms->integer_marks = marks;
            TcProgram *program[2] = {read_theory(terms, two_theories[0]), read_theory(terms, two_theories[1])};
            if (part) check_recycled_questions(terms, program);
            else {
                check_two_programs(terms, program);
                check_sorts_of_names(terms, program[0]);
                check_late_declarations(terms, program);
            }
            tc_program_free(program[0]);
            tc_program_free(program[1]);
            tc_terms_free(terms);
        }
}

/* A rule is tried wherever its left side can become the term, whatever either of them has outside:
 * a constructor, an unknown, an applied unknown, a collection with laws, a numeral. Each goal lists
 * every successor of a term, or asks for one proof. */
static void check_outer_constructors(void) {
#define TERMS \
    "(native-binder lam) (object-signature (Integer \"S\"))\n" \
    "(result-sort \"A\" \"S\") (result-sort \"B\" \"S\")\n" \
    "(result-sort \"F\" \"S\") (congruence \"F\" 0 \"S\") (context \"F\" 0)\n" \
    "(result-sort \"G\" \"S\") (congruence \"G\" 0 \"S\")\n" \
    "(result-sort \"Pair\" \"S\") (congruence \"Pair\" each \"S\") (context \"Pair\" each)\n" \
    "(result-sort \"Lam\" \"S\") (congruence \"Lam\" 0 (Arrow \"S\" \"S\") (body \"S\")) (context \"Lam\" 0 (body \"S\"))\n" \
    "(result-sort \"Let\" \"S\") (congruence \"Let\" 0 (Arrow \"S\" \"S\") (body \"S\")) (congruence \"Let\" 1 \"S\")\n"
#define BAGS TERMS \
    "(result-sort \"Par\" \"S\") (congruence \"Par\" each \"S\") (context \"Par\" each) (result-sort \"Stop\" \"S\")\n" \
    "(collection \"Par\" bag flatten (unit (\"Stop\")) (rest (HashBag \"S\")) (sort \"S\"))\n" \
    "(result-sort \"All\" \"S\") (congruence \"All\" 0 (HashBag \"S\")) (context \"All\" 0)\n"
#define RAISE TERMS "(rewrite r (at \"S\" (\"F\" $x) ~> (\"G\" $x)))\n"
#define WRAP TERMS "(rewrite r (at \"S\" $x ~> (\"G\" $x)))\n"
#define PUT TERMS "(rewrite r (at \"S\" (\"Let\" (x. (@apply $f x)) $a) ~> (@apply $f $a)))\n"
#define CHANGE TERMS "(rewrite r (at \"S\" (@apply $f (\"A\")) ~> (@apply $f (\"B\"))))\n"
#define EQUAL TERMS "(equation e (at \"S\" (\"F\" $x) = (\"G\" $x)))\n"
#define TWICE TERMS "(equation e (at \"S\" (\"F\" (\"F\" $x)) = $x))\n"
#define BETA TERMS "(equation e (at \"S\" (\"Let\" (x. (@apply $f x)) $a) = (@apply $f $a)))\n"
#define FIRST BAGS "(rewrite r (at \"S\" (\"Par\" (\"A\") $x) ~> (\"Par\" (\"B\") $x)))\n"
#define INSIDE BAGS "(rewrite r (at \"S\" (\"F\" $x) ~> (\"G\" $x)))\n"
#define FIELD BAGS "(rewrite r (at \"S\" (\"F\" (\"Par\" (\"A\") $x)) ~> $x))\n"
#define GROUP(kind, rest) TERMS \
    "(result-sort \"Par\" \"S\") (congruence \"Par\" each \"S\") (context \"Par\" each) (result-sort \"Stop\" \"S\")\n" \
    "(collection \"Par\" " kind " flatten (unit (\"Stop\")) (rest (" rest " \"S\")) (sort \"S\"))\n"
#define PARTS "(rewrite r (at \"S\" (\"Par\" (\"A\") (\"B\")) ~> (\"F\" (\"B\"))))\n" SECOND_PART
#define OPEN_PART "(rewrite r (at \"S\" (\"Par\" (@apply $f (\"A\")) (\"B\")) ~> (@apply $f (\"B\"))))\n" SECOND_PART
#define SECOND_PART "(rewrite s (at \"S\" (\"Par\" (\"F\" (\"A\")) (\"G\" (\"B\"))) ~> (\"A\")))\n" \
    "(successors \"S\" (\"Par\" (\"A\") (\"B\") (\"F\" (\"A\")) (\"G\" (\"B\"))))"
#define RAW BAGS "(rewrite r (at (HashBag \"S\") ((HashBag \"S\") (\"A\") (@rest $r)) ~> ((HashBag \"S\") (\"B\") (@rest $r))))\n"
    static const struct { const char *text; TcDecision status; const char *target[5]; } cases[] = {
        {RAISE "(successors \"S\" (\"Pair\" (\"F\" (\"A\")) (\"G\" (\"F\" (\"B\")))))", TC_DECIDED_ADMITTED,
         {"(\"Pair\" (\"G\" (\"A\")) (\"G\" (\"F\" (\"B\"))))"}},
        {RAISE "(successors \"S\" (\"Lam\" (x. (\"F\" x))))", TC_DECIDED_ADMITTED, {"(\"Lam\" (x. (\"G\" x)))"}},
        {RAISE "(successors \"S\" (\"Pair\" (\"A\") (\"B\")))", TC_DECIDED_ADMITTED, {NULL}},
        /* an unknown alone is every term */
        {WRAP "(successors \"S\" (\"Pair\" (\"A\") (\"Lam\" (x. x))))", TC_DECIDED_ADMITTED,
         {"(\"G\" (\"Pair\" (\"A\") (\"Lam\" (x. x))))", "(\"Pair\" (\"G\" (\"A\")) (\"Lam\" (x. x)))",
          "(\"Pair\" (\"A\") (\"G\" (\"Lam\" (x. x))))", "(\"Pair\" (\"A\") (\"Lam\" (x. (\"G\" x))))"}},
        /* so is the body of an applied unknown; outside it may be every constructor, which no search decides */
        {PUT "(successors \"S\" (\"Let\" (x. (\"Pair\" x (\"B\"))) (\"A\")))", TC_DECIDED_ADMITTED, {"(\"Pair\" (\"A\") (\"B\"))"}},
        {PUT "(successors \"S\" (\"Let\" (x. (\"B\")) (\"A\")))", TC_DECIDED_ADMITTED, {"(\"B\")"}},
        {CHANGE "(successors \"S\" (\"F\" (\"A\")))", TC_DECIDED_INTERRUPTED, {NULL}},
        {CHANGE "(prove \"S\" (\"F\" (\"A\")) ~> (\"F\" (\"B\")))", TC_DECIDED_INTERRUPTED, {NULL}},
        /* an equation holds in both directions, at the root and below every constructor */
        {EQUAL "(prove \"S\" (\"F\" (\"A\")) = (\"G\" (\"A\")))", TC_DECIDED_ADMITTED, {NULL}},
        {EQUAL "(prove \"S\" (\"G\" (\"A\")) = (\"F\" (\"A\")))", TC_DECIDED_ADMITTED, {NULL}},
        {EQUAL "(prove \"S\" (\"Lam\" (x. (\"Pair\" (\"G\" (\"F\" x)) x))) = (\"Lam\" (x. (\"Pair\" (\"F\" (\"G\" x)) x))))", TC_DECIDED_ADMITTED, {NULL}},
        {EQUAL "(prove \"S\" (\"F\" (\"A\")) = (\"G\" (\"B\")))", TC_DECIDED_DECLINED, {NULL}},
        {TWICE "(prove \"S\" (\"Pair\" (\"A\") (\"B\")) = (\"F\" (\"F\" (\"Pair\" (\"A\") (\"F\" (\"F\" (\"B\")))))))", TC_DECIDED_ADMITTED, {NULL}},
        {BETA "(prove \"S\" (\"Let\" (x. (\"Pair\" x (\"B\"))) (\"A\")) = (\"Pair\" (\"A\") (\"B\")))", TC_DECIDED_ADMITTED, {NULL}},
        /* a step may need an equation first: at the root, below the root */
        {TERMS "(rewrite r (at \"S\" (\"G\" $x) ~> $x)) (equation e (at \"S\" (\"G\" $x) = (\"F\" (\"Pair\" $x (\"B\")))))\n"
         "(successors \"S\" (\"F\" (\"Pair\" (\"A\") (\"B\"))))", TC_DECIDED_ADMITTED, {"(\"A\")"}},
        {TERMS "(rewrite r (at \"S\" (\"F\" (\"G\" $x)) ~> $x)) (equation e (at \"S\" (\"G\" $x) = (\"Pair\" $x $x)))\n"
         "(successors \"S\" (\"F\" (\"Pair\" (\"A\") (\"A\"))))", TC_DECIDED_ADMITTED, {"(\"A\")"}},
        {TERMS "(rewrite r (at \"S\" (\"F\" (\"G\" $x)) ~> $x)) (equation e (at \"S\" (\"G\" $x) = (\"Pair\" $x $x)))\n"
         "(successors \"S\" (\"F\" (\"Pair\" (\"A\") (\"B\"))))", TC_DECIDED_ADMITTED, {NULL}},
        /* a member alone is a bag with the unit; a bag inside a bag is no other constructor */
        {FIRST "(successors \"S\" (\"A\"))", TC_DECIDED_ADMITTED, {"(\"B\")"}},
        {FIRST "(successors \"S\" (\"B\"))", TC_DECIDED_ADMITTED, {NULL}},
        {FIRST "(successors \"S\" (\"Par\" (\"F\" (\"B\")) (\"A\")))", TC_DECIDED_ADMITTED, {"(\"Par\" (\"B\") (\"F\" (\"B\")))"}},
        {INSIDE "(successors \"S\" (\"Par\" (\"F\" (\"A\")) (\"F\" (\"B\"))))", TC_DECIDED_ADMITTED,
         {"(\"Par\" (\"F\" (\"B\")) (\"G\" (\"A\")))", "(\"Par\" (\"F\" (\"A\")) (\"G\" (\"B\")))"}},
        {FIELD "(successors \"S\" (\"F\" (\"A\")))", TC_DECIDED_ADMITTED, {"(\"Stop\")"}},
        {FIELD "(successors \"S\" (\"F\" (\"Par\" (\"B\") (\"A\"))))", TC_DECIDED_ADMITTED, {"(\"B\")"}},
        {FIELD "(successors \"S\" (\"F\" (\"B\")))", TC_DECIDED_ADMITTED, {NULL}},
        /* every rule sees every part of a flattening collection, also after a rule that was not decided at one */
        {GROUP("bag", "HashBag") PARTS, TC_DECIDED_ADMITTED,
         {"(\"Par\" (\"F\" (\"A\")) (\"F\" (\"B\")) (\"G\" (\"B\")))", "(\"Par\" (\"A\") (\"A\") (\"B\"))"}},
        {GROUP("bag", "HashBag") OPEN_PART, TC_DECIDED_INTERRUPTED, {"(\"Par\" (\"A\") (\"A\") (\"B\"))"}},
        {GROUP("set", "HashSet") OPEN_PART, TC_DECIDED_INTERRUPTED,
         {"(\"Par\" (\"A\") (\"B\"))", "(\"Par\" (\"A\") (\"B\") (\"G\" (\"B\")))",
          "(\"Par\" (\"A\") (\"B\") (\"F\" (\"A\")))", "(\"Par\" (\"A\") (\"B\") (\"F\" (\"A\")) (\"G\" (\"B\")))"}},
        {GROUP("vec", "Vec") PARTS, TC_DECIDED_ADMITTED,
         {"(\"Par\" (\"F\" (\"B\")) (\"F\" (\"A\")) (\"G\" (\"B\")))", "(\"Par\" (\"A\") (\"B\") (\"A\"))"}},
        {GROUP("vec", "Vec") OPEN_PART, TC_DECIDED_INTERRUPTED, {"(\"Par\" (\"A\") (\"B\") (\"A\"))"}},
        /* a carrier without a constructor around it, alone and in a field */
        {RAW "(successors (HashBag \"S\") ((HashBag \"S\") (\"B\") (\"A\")))", TC_DECIDED_ADMITTED, {"((HashBag \"S\") (\"B\") (\"B\"))"}},
        {RAW "(successors \"S\" (\"All\" ((HashBag \"S\") (\"A\") (\"G\" (\"A\")))))", TC_DECIDED_ADMITTED,
         {"(\"All\" ((HashBag \"S\") (\"B\") (\"G\" (\"A\"))))"}},
        {RAW "(successors \"S\" (\"Par\" (\"A\") (\"B\")))", TC_DECIDED_ADMITTED, {NULL}},
        /* an unknown met twice before the difference, and numerals */
        {TERMS "(rewrite r (at \"S\" (\"Pair\" $x (\"Pair\" $x (\"A\"))) ~> $x))\n"
         "(successors \"S\" (\"Pair\" (\"F\" (\"A\")) (\"Pair\" (\"F\" (\"A\")) (\"A\"))))", TC_DECIDED_ADMITTED, {"(\"F\" (\"A\"))"}},
        {TERMS "(rewrite r (at \"S\" (\"Pair\" $x (\"Pair\" $x (\"A\"))) ~> $x))\n"
         "(successors \"S\" (\"Pair\" (\"F\" (\"A\")) (\"Pair\" (\"F\" (\"B\")) (\"B\"))))", TC_DECIDED_ADMITTED, {NULL}},
        {TERMS "(rewrite r (at \"S\" (\"Pair\" 7 $x) ~> $x))\n"
         "(successors \"S\" (\"Pair\" (\"Pair\" 007 1) (\"Pair\" 8 (\"Pair\" 99999999999999999999 7))))", TC_DECIDED_ADMITTED,
         {"(\"Pair\" 1 (\"Pair\" 8 (\"Pair\" 99999999999999999999 7)))"}}};
#undef TERMS
#undef BAGS
#undef RAISE
#undef WRAP
#undef PUT
#undef CHANGE
#undef EQUAL
#undef TWICE
#undef BETA
#undef FIRST
#undef INSIDE
#undef FIELD
#undef GROUP
#undef PARTS
#undef OPEN_PART
#undef SECOND_PART
#undef RAW
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i) {
        TcTerms *terms = tc_terms_new();
        TcDeclarations declarations;
        TcSyntaxError error = {0};
        TcProgram *program = tc_read_program(terms, cases[i].text, strlen(cases[i].text), &declarations, &error);
        if (!program) fprintf(stderr, "%s\n%s\n", cases[i].text, error.message);
        assert(program && declarations.goal.sort);
        ProgramView view = tc_program_view(program);
        TcInterpretation how = {.step = TC_STEP_ONE, .budget = 100000};
        uint64_t remaining = how.budget;
        char *found = NULL;
        size_t length = 0;
        FILE *out = open_memstream(&found, &length);
        assert(out);
        TcDecision status = tc_prove_in_view(terms, &view, &how, declarations.goal, &remaining, out);
        assert(fclose(out) == 0);
        size_t steps = 0, expected = 0;
        for (const char *at = found; (at = strstr(at, "(successor ")); ++at) ++steps;
        bool all = status == cases[i].status;
        for (; expected < 5 && cases[i].target[expected]; ++expected) {
            char line[256];
            snprintf(line, sizeof line, "(successor %s (witness ", cases[i].target[expected]);
            const char *at = strstr(found, line);
            all &= at && !strstr(at + 1, line);
        }
        if (!all || steps != expected) fprintf(stderr, "%s\nstatus %d\n%s", cases[i].text, (int)status, found);
        assert(all && steps == expected);
        free(found);
        tc_program_free(program);
        tc_terms_free(terms);
    }
}

/* No step is at an address outside the term, whatever constructors the address passes. */
static void check_addresses(void) {
    TcTerms *terms = tc_terms_new();
    TcProgram *program = read_theory(terms,
        "(native-binder lam)\n"
        "(telescope \"Zero\" (result \"N\")) (telescope \"Succ\" (Pi \"N\" (n. (result \"N\"))))\n"
        "(telescope \"Low\" (Pi \"N\" (n. (result (\"Below\" (\"Succ\" n))))))\n"
        "(telescope \"High\" (Pi \"N\" (n. (Pi (\"Below\" n) (i. (result (\"Below\" (\"Succ\" n))))))))\n"
        "(context \"High\" 1)\n"
        "(rewrite r (at (\"Below\" (\"Succ\" (\"Zero\"))) (\"Low\" (\"Zero\")) ~> (\"Low\" (\"Zero\"))))\n");
    TcTerm term = read_term(terms, "(\"High\" (\"Succ\" (\"Zero\")) (\"Low\" (\"Zero\")))");
    static const struct { uint32_t port[3]; size_t depth; TcDecision status; } addresses[] = {
        {{1}, 1, TC_DECIDED_ADMITTED}, {{0}, 0, TC_DECIDED_DECLINED}, {{2}, 1, TC_DECIDED_DECLINED},
        {{1, 1}, 2, TC_DECIDED_DECLINED}, {{1, 0, 0}, 3, TC_DECIDED_DECLINED}, {{1, 0, 5}, 3, TC_DECIDED_DECLINED}};
    TcInterpretation how = {.step = TC_STEP_ONE, .budget = 100000};
    for (size_t i = 0; i < sizeof(addresses) / sizeof(*addresses); ++i) {
        uint64_t remaining = 2 * how.budget;
        TcTerm result = 0;
        /* also right after an address that exists */
        assert(tc_contract_at(program, 0, &how, term, addresses[0].port, 1, &result, &remaining) == TC_DECIDED_ADMITTED);
        result = 0;
        TcDecision status = tc_contract_at(program, 0, &how, term, addresses[i].port, addresses[i].depth, &result, &remaining);
        if (status != addresses[i].status) fprintf(stderr, "address %zu: status %d\n", i, (int)status);
        assert(status == addresses[i].status && result == (status == TC_DECIDED_ADMITTED ? term : 0));
    }
    tc_program_free(program);
    tc_terms_free(terms);
}

/* What a judgment writes into the table it reads again as the same term, and an operand
 * that a proof addresses is written as it was read. The terms are all small expressions of a
 * symbol, a literal, a comma, a string and a number, some of them applied or under a binder. */
static void check_written_terms(void) {
    TcTerms *terms = tc_terms_new();
    tr_ctx *judgments = tr_ctx_on_heads(terms);
    TcTerm zero = tc_integer(terms, 0);
    TcTerm bound = tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1);
    TcTerm made[8192] = {tc_symbol(terms, "f", 1), tc_symbol(terms, "true", 4), tc_symbol(terms, ",", 1),
                         tc_string(terms, "f", 1), tc_integer(terms, 7)};
    size_t count = 5;
    for (unsigned depth = 0; depth < 2; ++depth) {
        size_t smaller = count;
        made[count++] = tc_expression(terms, NULL, 0);
        for (size_t i = 0; i < smaller; ++i) {
            TcTerm body = tc_expression(terms, (TcTerm[]){made[i], bound}, 2);
            made[count++] = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
            made[count++] = tc_expression(terms, &made[i], 1);
            for (size_t j = 0; j < smaller; ++j) {
                made[count++] = tc_expression(terms, (TcTerm[]){made[i], made[j]}, 2);
                if (!depth) made[count++] = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){made[i], made[j]}, 2);
            }
        }
    }
    assert(count < sizeof(made) / sizeof(*made));
    for (size_t i = 0; i < count; ++i) {
        tr_term value = tr_term_of(judgments, made[i]), operand = tr_operand_of(judgments, made[i]);
        assert(value && tr_term_of(judgments, tr_value_written(judgments, value)) == value);
        assert(operand && tr_operand_written(judgments, operand) == made[i]);
    }
    tr_ctx_free(judgments);
    tc_terms_free(terms);
}

/* Bound indices in a closed domain are independent of the caller.
 * A loose index or a private opening cannot become a root parameter. */
static void check_local_closure(void) {
    TcTerms *terms = tc_terms_new();
    TcTerm zero = tc_integer(terms, 0), one = tc_integer(terms, 1);
    TcTerm inner = tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1);
    TcTerm outer = tc_binding_form(terms, TC_BINDER_INDEX, &one, 1);
    TcTerm own = tc_binding_form(terms, TC_BINDER_LAMBDA, &inner, 1);
    TcTerm loose = tc_binding_form(terms, TC_BINDER_LAMBDA, &outer, 1);
    TcTerm closed = tc_binding_form(terms, TC_BINDER_LAMBDA, &loose, 1);
    TcTerm name = tc_binding_form(terms, TC_BINDER_NAME, &one, 1);
    TcTerm escaped = tc_binding_form(terms, TC_BINDER_LAMBDA, &name, 1);
    assert(tc_locally_closed(terms, own) == TC_DECIDED_ADMITTED);
    assert(tc_locally_closed(terms, loose) == TC_DECIDED_DECLINED);
    assert(tc_locally_closed(terms, closed) == TC_DECIDED_ADMITTED);
    assert(tc_locally_closed(terms, name) == TC_DECIDED_DECLINED);
    assert(tc_locally_closed(terms, escaped) == TC_DECIDED_DECLINED);
    assert(tc_locally_closed(terms, tc_unknown(terms, 0)) == TC_DECIDED_DECLINED);
    tc_terms_free(terms);
}

/* Four semantic results. In particular a cut and an unsupported
 * intersection are neither negative answers nor evidence of absence. */
static void check_scoped_verdicts(void) {
    TcTerms *terms = tc_terms_new();
    TcTerm zero = tc_integer(terms, 0), one = tc_integer(terms, 1);
    TcTerm a = tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1);
    TcTerm b = tc_binding_form(terms, TC_BINDER_INDEX, &one, 1);
    TcTerm x = tc_unknown(terms, 0), y = tc_unknown(terms, 1);
    TcTerm targets[] = {a, b, tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){y,b}, 2)};
    TcTerm call = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){x,a}, 2);
    for (unsigned d = 0; d < 2; ++d) {
        call = tc_binding_form(terms, TC_BINDER_LAMBDA, &call, 1);
        for (size_t i = 0; i < 3; ++i)
            targets[i] = tc_binding_form(terms, TC_BINDER_LAMBDA, &targets[i], 1);
    }
    const TcScopedVerdict expected[] = {TC_SCOPED_ADMITTED, TC_SCOPED_REFUSED, TC_SCOPED_UNDECIDED};
    for (size_t i = 0; i < 3; ++i) {
        uint32_t total = 2;
        uint64_t fuel = 32;
        TcTerm values[2] = {0,0};
        assert(tc_scoped_request(terms, TC_SCOPED_SOLVE, call, targets[i], 2, values,
                                 &total, &fuel) == expected[i]);
    }
    for (uint64_t cut = 0; cut < 3; ++cut) {
        uint64_t fuel = cut;
        uint32_t total = 2;
        TcTerm values[2] = {one,one};
        assert(tc_scoped_request(terms, TC_SCOPED_SOLVE, call, targets[0], 2, values,
                                 &total, &fuel) == TC_SCOPED_EXHAUSTED);
        assert(!fuel && total == 2 && values[0] == one && values[1] == one);
    }
    tc_terms_free(terms);
}

/* A local escaping through a constructor must inherit the outer
 * variable's level. A sibling that made no such link keeps its level. */
static void check_name_levels(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *s = tr_state_new(ctx);
    tr_state_set_backend(s, TR_BACKEND_C);
    tr_term vars[2];
    tr_result opened = {.locals = vars};
    const uint32_t levels[] = {0, 2}, names[] = {1};
    tr_firing_ext scope = {.local_levels = levels, .fresh_levels = names};
    tr_firing open = {.locals = 2, .fresh = 1};
    assert(tr_fire_ext(s, &open, &scope, &opened) == TR_ADMITTED);
    assert(tr_vars(s) == 2 && tr_names(s) == 1);
    tr_state *branch = tr_state_fork_frame(s);
    tr_term box = tr_app(ctx, tr_symbol(ctx, "Box", 1), &vars[1]);
    tr_eq link = {vars[0], box};
    tr_firing tell = {.tells = &link, .ntells = 1};
    assert(tr_fire(branch, &tell, NULL) == TR_ADMITTED);
    /* Lowering can give the variable a fresh representative. Ask
     * about that representative, retaining the original occurrence. */
    tr_term lowered = TR_NONE;
    assert(tr_resolve_checked(branch, vars[1], &lowered) == TR_ADMITTED);
    assert(tr_term_kind(ctx, lowered) == TR_VAR);
    assert(tr_state_var_level(branch, tr_term_index(ctx, lowered)) == 0);
    assert(tr_state_var_level(s, tr_term_index(ctx, vars[1])) == 2);
    link = (tr_eq){vars[1], tr_name(ctx, 0)};
    uint64_t before = tr_state_revision(branch);
    assert(tr_fire(branch, &tell, NULL) == TR_REFUSED);
    assert(tr_state_revision(branch) == before && !tr_bound(branch, tr_term_index(ctx, lowered)));
    assert(tr_fire(s, &tell, NULL) == TR_ADMITTED);
    tr_state_free(branch);
    tr_state_free(s);
    tr_ctx_free(ctx);
}

/* An unknown takes a term if it sees the names in it, however deep they lie.
 * A name that it is applied to becomes a binder of its value. The levels of
 * the names grow with the name but for one that nothing sees, and the state is
 * told so or not. */
enum { VALUE_NAMES = 5 };

static tr_term term_with_names(tr_ctx *ctx, tr_term first, tr_term second) {
    const uint32_t pair = tr_symbol(ctx, "pair", 2);
    for (int i = 0; i < 64; ++i) second = tr_app(ctx, pair, (tr_term[]){second, second});
    first = tr_app(ctx, pair, (tr_term[]){first, tr_bvar(ctx, 0)});
    return tr_lam(ctx, tr_app(ctx, pair, (tr_term[]){first, second}));
}

/* Whether the equation has a solution, and what the term is under it. */
static bool takes(const tr_state *s, tr_term left, tr_term right, tr_term asked, tr_term value) {
    tr_state *branch = tr_state_fork_frame(s);
    tr_eq equation = {left, right};
    tr_firing tell = {.tells = &equation, .ntells = 1};
    tr_verdict verdict = tr_fire(branch, &tell, NULL);
    assert(verdict == TR_ADMITTED || verdict == TR_REFUSED);
    if (verdict == TR_ADMITTED) {
        tr_term found = TR_NONE;
        assert(tr_resolve_checked(branch, asked, &found) == TR_ADMITTED);
        assert(found == value);
    }
    tr_state_free(branch);
    return verdict == TR_ADMITTED;
}

static void check_names_in_values(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *s = tr_state_new(ctx);
    tr_state_set_backend(s, TR_BACKEND_C);
    tr_term unknown = TR_NONE, constant = tr_const(ctx, "c");
    tr_result opened = {.locals = &unknown};
    assert(tr_fire(s, &(tr_firing){.locals = 1, .fresh = VALUE_NAMES}, &opened) == TR_ADMITTED);
    for (uint32_t hidden = VALUE_NAMES + 1; hidden-- > 0;)
        for (uint32_t level = 0; level <= VALUE_NAMES; ++level)
            for (int told = 0; told < 2; ++told) {
                bool sees[VALUE_NAMES];
                uint32_t *levels = tr_state_open_name_levels(s, 0, VALUE_NAMES);
                for (uint32_t i = 0; i < VALUE_NAMES; ++i) {
                    levels[i] = i == hidden ? UINT32_MAX : i + 1;
                    sees[i] = levels[i] <= level;
                }
                if (told) tr_state_order_names(s, hidden);
                tr_state_set_var_level(s, tr_term_index(ctx, unknown), level);
                for (uint32_t i = 0; i < VALUE_NAMES; ++i)
                    for (uint32_t j = 0; j < VALUE_NAMES; ++j) {
                        const uint32_t names[] = {i, j};
                        tr_term term = term_with_names(ctx, tr_name(ctx, i), tr_name(ctx, j));
                        assert(takes(s, unknown, term, unknown, term) == (sees[i] && sees[j]));
                        for (int k = 0; k < 2; ++k) {
                            tr_term given = tr_name(ctx, names[k]), parts[2];
                            if (sees[names[k]]) continue;
                            bool expected = true;
                            for (int m = 0; m < 2; ++m) {
                                parts[m] = names[m] == names[k] ? constant : tr_name(ctx, names[m]);
                                expected &= names[m] == names[k] || sees[names[m]];
                            }
                            assert(takes(s, tr_apply(ctx, unknown, &given, 1), term,
                                         tr_apply(ctx, unknown, &constant, 1),
                                         term_with_names(ctx, parts[0], parts[1])) == expected);
                        }
                    }
                /* a level that one name gets later counts */
                tr_state *later = tr_state_fork_frame(s);
                tr_term first = tr_name(ctx, 0), term = term_with_names(ctx, first, first);
                tr_state_set_name_level(later, 0, level + 1);
                assert(!takes(later, unknown, term, unknown, term));
                tr_state_free(later);
            }
    tr_state_free(s);
    tr_ctx_free(ctx);
}

/* Delayed apartness follows variable aliases. A contradictory final
 * binding must leave the entire history available to another branch. */
static void check_residuals(void) {
    tr_ctx *ctx = tr_ctx_new();
    for (uint32_t count = 2; count <= 64; count *= 2) {
        tr_state *s = tr_state_new(ctx);
        tr_state_set_backend(s, TR_BACKEND_C);
        tr_term vars[64], red = tr_const(ctx, "red"), blue = tr_const(ctx, "blue");
        tr_result output = {.locals = vars};
        tr_firing declare = {.locals = count};
        assert(tr_fire(s, &declare, &output) == TR_ADMITTED);
        tr_eq forbid = {vars[count - 1], red};
        assert(tr_fire(s, &(tr_firing){.apart = &forbid, .napart = 1}, NULL) == TR_ADMITTED);
        for (uint32_t i = count - 1; i; --i) {
            tr_eq link = {vars[i], vars[i - 1]};
            assert(tr_fire(s, &(tr_firing){.tells = &link, .ntells = 1}, NULL) == TR_ADMITTED);
        }
        tr_state *branch = tr_state_fork_frame(s);
        tr_eq set = {vars[0], red};
        tr_firing tell = {.tells = &set, .ntells = 1};
        uint64_t before = tr_state_revision(branch);
        assert(tr_fire(branch, &tell, NULL) == TR_REFUSED);
        assert(tr_state_revision(branch) == before && tr_state_equal(s, branch));
        set.right = blue;
        assert(tr_fire(branch, &tell, NULL) == TR_ADMITTED);
        assert(tr_state_revision(branch) == before + 1 && !tr_apart_count(branch));
        assert(tr_apart_count(s) == 1 && !tr_bound(s, 0));
        tr_state_free(branch);
        tr_state_free(s);
    }
    tr_ctx_free(ctx);
}

static tr_term term_of(tr_ctx *ctx, const char *name, tr_term first, tr_term second) {
    return tr_app(ctx, tr_symbol(ctx, name, second ? 2 : 1), (tr_term[]){first, second});
}

static tr_verdict tells(tr_state *s, tr_term left, tr_term right) {
    return tr_fire(s, &(tr_firing){.tells = &(tr_eq){left, right}, .ntells = 1}, NULL);
}

/* What `tr_state_visit_terms` visits is all that a state has to keep: the values of its unknowns, the equations that hold
 * in it, what has to stay apart, and the atoms. So it says the same when other terms have the numbers of the rest. */
static bool keep_term(tr_term term, void *kept) { return tc_retain_term(kept, term); }
static bool keep_state(TcRetainer *kept, const void *state) { return tr_state_visit_terms(state, keep_term, kept); }

static void check_kept_state(void) {
    for (int turn = 0; turn < 2; ++turn) {
        tr_ctx *ctx = tr_ctx_new();
        TcTerms *terms = tr_ctx_table(ctx);
        tr_state *s = tr_state_new(ctx);
        tr_state_set_backend(s, TR_BACKEND_C);
        tr_term vars[3];
        assert(tr_fire(s, &(tr_firing){.locals = 3}, &(tr_result){.locals = vars}) == TR_ADMITTED);
        tr_term a = tr_const(ctx, "a"), apart = term_of(ctx, "apart", a, 0);
        tr_eq told = {vars[0], term_of(ctx, "value", a, vars[1])}, forbidden = {vars[2], apart};
        tr_make made = {.label = term_of(ctx, "atom", a, vars[1])};
        assert(tr_fire(s, &(tr_firing){.tells = &told, .ntells = 1, .apart = &forbidden, .napart = 1, .makes = &made, .nmakes = 1},
                       NULL) == TR_ADMITTED);
        tr_state_add_bubble_eq(s, term_of(ctx, "left", a, 0), term_of(ctx, "right", a, 0));
        size_t before = terms->nodes;
        if (turn) {
            assert(tc_terms_collect_from(terms, 1, keep_state, s));
            for (int i = 0; terms->nodes < 2 * before; ++i) term_of(ctx, i % 2 ? "other" : "others", tr_code(ctx, i), 0);
        }
        a = tr_const(ctx, "a");
        apart = term_of(ctx, "apart", a, 0);
        tr_term value = term_of(ctx, "value", a, tr_var(ctx, 1)), label;
        assert(tr_resolve(s, tr_var(ctx, 0)) == value);
        assert(tr_next_present(s, 0, &label) && tr_resolve(s, label) == term_of(ctx, "atom", a, tr_var(ctx, 1)));
        assert(tells(s, tr_var(ctx, 2), apart) == TR_REFUSED && tells(s, tr_var(ctx, 2), a) == TR_ADMITTED);
        assert(tells(s, term_of(ctx, "left", a, 0), apart) == TR_REFUSED);
        assert(tells(s, term_of(ctx, "left", a, 0), term_of(ctx, "right", a, 0)) == TR_ADMITTED);
        tr_state_free(s);
        tr_ctx_free(ctx);
    }
}

static TcTerm atom(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

/* One typed input has exactly the same observations through both front
 * ends, including failure, work charged at each advance and evidence. */
static void compare_readers(TcJudgments *declarations, TcProgram *program, TcJudgmentStore *host,
                            size_t index, const TcJudgmentGoal *goal, bool answered) {
    const uint64_t limits[] = {1, 100000};
    for (size_t i = 0; i < 2; i++) {
        char *reports[2] = {NULL, NULL};
        size_t used[2] = {0, 0}, turns[2] = {0, 0};
        TcInterpretation how = {.budget = limits[i]};
        for (size_t j = 0; j < 2; ++j) {
            TcJudgmentRead *read = j ? tc_judgment_read_goal(declarations, program, &how, host, goal) :
                                      tc_judgment_read_open(declarations, program, &how, host, index);
            assert(read);
            TcJudgmentReadStatus status;
            do {
                size_t work = 0;
                status = tc_judgment_read_advance(read, 1, &work);
                used[j] += work;
                ++turns[j];
            } while (status == TC_JUDGMENT_READ_PAUSED);
            assert(status == TC_JUDGMENT_READ_FINISHED);
            size_t width;
            FILE *out = open_memstream(&reports[j], &width);
            TcJudgmentResult result;
            assert(out && tc_judgment_read_result(read, &result));
            assert(!tc_judgment_write_answer(read, result.answers, out));
            if (result.answers) assert(tc_judgment_write_answer(read, 0, out));
            assert(i == 0 || (result.answers > 0) == answered);
            assert(tc_judgment_read_print(read, out) && fclose(out) == 0);
            tc_judgment_read_close(read);
        }
        assert(used[0] == used[1] && turns[0] == turns[1] && !strcmp(reports[0], reports[1]));
        free(reports[0]);
        free(reports[1]);
    }
}

static void check_goal_vectors(void) {
    const char *text =
        "(native-binder lam)\n"
        "(telescope Zero (result Nat)) (telescope One (result Nat))\n"
        "(telescope Tag (Pi Nat (n. (result (Tagged n)))))\n"
        "(mode has (in 1) (out 0) (telescope (Pi Nat (n. (Pi (Tagged n) (x. (result Claim)))))))\n"
        "(infer hit --- (has (Tag Zero) Zero))\n"
        "(derive (has Zero (Tag Zero)) (shared))\n"
        "(derive (has Zero (Tag One)) (shared))\n"
        "(mode id (in $arg) (out $result)) (infer returns --- (id $x $x))\n"
        "(derive (id (lam ^0) (lam ^0)) (shared))\n"
        "(derive (id (lam (lam ^1)) (lam (lam ^0))) (shared))\n"
        "(derive (id One One) (suggest One Zero))\n";
    TcTerms *terms = tc_terms_new();
    TcDeclarations d;
    TcSyntaxError err = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &d, &err);
    if (!program) fprintf(stderr, "%zu %s\n", err.line, err.message);
    assert(program && d.judgments);
    ReadSource source = {0};
    TcJudgmentStore host = {
        .ops = {.store = &source, .import = read_import}, .size = read_size, .revision = read_revision};
    TcTerm zero = atom(terms, "Zero"), one = atom(terms, "One");
    TcTerm tag[2] = {atom(terms, "Tag"), zero};
    TcTerm args[2] = {zero, tc_expression(terms, tag, 2)};
    TcJudgmentGoal goal = {.name = "has", .count = 2, .arguments = args, .shared = true};
    compare_readers(d.judgments, program, &host, 0, &goal, true);
    tag[1] = one;
    args[1] = tc_expression(terms, tag, 2);
    compare_readers(d.judgments, program, &host, 1, &goal, false);

    TcTerm i = tc_integer(terms, 0), j = tc_integer(terms, 1);
    TcTerm x = tc_binding_form(terms, TC_BINDER_INDEX, &i, 1);
    TcTerm y = tc_binding_form(terms, TC_BINDER_INDEX, &j, 1);
    TcTerm xx = tc_binding_form(terms, TC_BINDER_LAMBDA, &x, 1);
    TcTerm xy = tc_binding_form(terms, TC_BINDER_LAMBDA, &y, 1);
    goal.name = "id";
    args[0] = args[1] = xx;
    compare_readers(d.judgments, program, &host, 2, &goal, true);
    args[0] = tc_binding_form(terms, TC_BINDER_LAMBDA, &xy, 1);
    args[1] = tc_binding_form(terms, TC_BINDER_LAMBDA, &xx, 1);
    compare_readers(d.judgments, program, &host, 3, &goal, false);
    args[0] = args[1] = one;
    goal.shared = false;
    goal.suggested = (TcTerm[]){one,zero};
    goal.suggestions = 2;
    compare_readers(d.judgments, program, &host, 4, &goal, true);

    TcInterpretation how = {.budget = 100000};
    goal.suggested = &x;
    goal.suggestions = 1;
    assert(!tc_judgment_read_goal(d.judgments, program, &how, &host, &goal));
    goal.suggestions = 0;
    args[0] = x;
    assert(!tc_judgment_read_goal(d.judgments, program, &how, &host, &goal));
    args[0] = tc_local(terms, 0);
    assert(!tc_judgment_read_goal(d.judgments, program, &how, &host, &goal));
    args[0] = one;
    goal.count = 1;
    assert(!tc_judgment_read_goal(d.judgments, program, &how, &host, &goal));
    goal.count = 2;
    goal.name = "undeclared";
    assert(!tc_judgment_read_goal(d.judgments, program, &how, &host, &goal));
    tc_judgments_free(d.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

/* A borrowed array may be edited in place between complete calls.
 * The table contents, including a second possible answer, are part
 * of the question. A previously checked witness is insufficient. */
static void check_functional_snapshots(void) {
    const char *source =
        "(result-sort root T) (result-sort A T) (result-sort B T)\n"
        "(rewrite read (at T (root) ~> $x (when (relation \"key\" (sorts T) $x))))\n"
        "(successors T (root))";
    TcTerms *terms = tc_terms_new();
    TcDeclarations d;
    TcSyntaxError err = {0};
    TcProgram *program = tc_read_program(terms, source, strlen(source), &d, &err);
    assert(program);
    TcFunctional *plan = tc_functional_prepare(terms, program);
    assert(plan);
    tc_functional_share(plan);
    TcTerm a = tc_expression(terms, (TcTerm[]){tc_symbol(terms, "A", 1)}, 1);
    TcTerm b = tc_expression(terms, (TcTerm[]){tc_symbol(terms, "B", 1)}, 1);
    TcTerm tuple = tc_symbol(terms, "tuple", 5);
    TcTerm rows[] = {
        tc_symbol(terms, "relation-table", 14), tc_string(terms, "key", 3),
        tc_expression(terms, (TcTerm[]){tc_symbol(terms, "sorts", 5), d.goal.sort}, 2),
        tc_expression(terms, (TcTerm[]){tuple, a}, 2),
        tc_expression(terms, (TcTerm[]){tuple, b}, 2)
    };
    TcInterpretation how = {.budget = 100000};
    uint64_t remaining = how.budget;
    TcTerm table = tc_expression(terms, rows, 4);
    TcCheckedCall first = tc_functional_call(plan, &how, &table, 1, d.goal.sort, d.goal.source, &remaining);
    assert(first.status == TC_CALL_CHECKED && first.value == a && !first.searched);
    table = tc_expression(terms, rows, 5);
    remaining = how.budget;
    TcCheckedCall two = tc_functional_call(plan, &how, &table, 1, d.goal.sort, d.goal.source, &remaining);
    assert(two.status == TC_CALL_AMBIGUOUS && !two.value && !two.claim);
    rows[3] = rows[4];
    table = tc_expression(terms, rows, 4);
    remaining = how.budget;
    TcCheckedCall next = tc_functional_call(plan, &how, &table, 1, d.goal.sort, d.goal.source, &remaining);
    assert(next.status == TC_CALL_CHECKED && next.value == b && !next.searched);
    tc_functional_free(plan);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_functional_calls(void) {
    const char *programs[] = {
        "(result-sort root T) (result-sort choose T) (result-sort A T) (result-sort B T) (result-sort C T)\n"
        "(rewrite base (at T (choose) ~> (A)))\n"
        "(rewrite a (at T (root) ~> (B) (when (step T (choose) (A)) (step T (choose) (A)))))\n"
        "(rewrite b (at T (root) ~> (C) (when (step T (choose) (B)))))\n"
        "(successors T (root))",
        "(result-sort root T) (result-sort A T) (result-sort B T)\n"
        "(rewrite a (at T (root) ~> (A))) (rewrite b (at T (root) ~> (B))) (successors T (root))",
        "(native-binder lam)\n"
        "(telescope A (result T)) (telescope Open (Pi (Arrow T T) (f. (Pi T (x. (result T))))))\n"
        "(rewrite Open (at T (Open (x. (@apply $f x)) $a) ~> (@apply $f $a)))\n"
        "(successors T (Open (x. x) (A)))",
        "(result-sort root T) (result-sort A T)\n"
        "(rewrite loop (at T (root) ~> (A) (when (step T (root) (A)))))\n"
        "(rewrite base (at T (root) ~> (A))) (successors T (root))",
        /* Both rules apply: their sort is one, written in two ways. */
        "(native-binder lam) (result-sort \"T\" \"Sort\") (result-sort \"U\" \"Sort\")\n"
        "(telescope \"f\" (Pi \"Sort\" (A. (result (Arrow A \"U\")))))\n"
        "(telescope \"g\" (Pi \"Sort\" (A. (result (Arrow A \"U\")))))\n"
        "(telescope \"h\" (Pi \"Sort\" (A. (result (Arrow A \"U\")))))\n"
        "(rewrite a (at (Arrow $A \"U\") (\"f\" $A) ~> (\"g\" $A)))\n"
        "(rewrite b (at (Arrow \"T\" \"U\") (\"f\" (\"T\")) ~> (\"h\" (\"T\"))))\n"
        "(successors (Arrow \"T\" \"U\") (\"f\" (\"T\")))"
    };
    for (size_t i = 0; i < sizeof(programs)/sizeof(*programs); ++i) {
        TcTerms *t = tc_terms_new();
        TcDeclarations d;
        TcSyntaxError err = {0};
        TcProgram *p = tc_read_program(t, programs[i], strlen(programs[i]), &d, &err);
        assert(p);
        ProgramView view = tc_program_view(p);
        TcInterpretation how = {.budget = 100000};
        uint64_t remaining = how.budget;
        TcFunctional *plan = tc_functional_prepare(t, p);
        assert(plan);
        tc_functional_share(plan);
        TcCheckedCall answer = tc_functional_call(plan, &how, NULL, 0, d.goal.sort, d.goal.source, &remaining);
        if (i == 1 || i == 4) {
            assert(answer.status == TC_CALL_AMBIGUOUS && !answer.value && !answer.claim);
        } else {
            assert(answer.status == TC_CALL_CHECKED && answer.searched == (i >= 2));
            if (i == 0) {
                assert(answer.hits == 2);
                remaining = how.budget;
                TcCheckedCall again = tc_functional_call(plan, &how, NULL, 0,
                                                         d.goal.sort, d.goal.source, &remaining);
                assert(again.status == TC_CALL_CHECKED && again.claim == answer.claim &&
                       again.value == answer.value && !again.calls && again.hits == 1);
                assert(remaining + 1 < how.budget);
                assert(tc_terms_collect(t, t->nodes, NULL, 0));
                remaining = how.budget;
                again = tc_functional_call(plan, &how, NULL, 0, d.goal.sort, d.goal.source, &remaining);
                assert(again.status == TC_CALL_CHECKED && again.calls == answer.calls);
            }
            TcProofCursor *cursor = NULL;
            remaining = how.budget;
            assert(tc_proof_cursor_open(t, &view, &how, d.goal, (TcOpenScope){0}, &remaining,
                                        &cursor) == TC_DECIDED_ADMITTED);
            TcProofAnswer expected;
            do { expected = tc_proof_cursor_next(cursor, TC_PROOF_WHEN_NEEDED, &remaining); } while (!expected.value && expected.more);
            assert(expected.value == answer.value && expected.claim == answer.claim);
            tc_proof_cursor_free(cursor);
            TcGoal changed = {0};
            assert(tc_decode_proof_goal(t, answer.claim, &changed));
            changed.target = d.goal.source;
            TcTerm forged = tc_close_proof_claim(t, changed, (TcOpenScope){0}, changed.witness);
            assert(tc_check_proof_claim(t, &view, &how, forged, &remaining, NULL, false) == TC_DECIDED_DECLINED);
        }
        remaining = 1;
        answer = tc_functional_call(plan, &how, NULL, 0, d.goal.sort, d.goal.source, &remaining);
        assert(answer.status == TC_CALL_UNFINISHED && !answer.claim && !answer.value);
        tc_functional_free(plan);
        tc_program_free(p);
        tc_terms_free(t);
    }
}

/* ---- Terms with binders, computed independently of the solver ----------
 * A variable is counted from the nearest binder. A tuple is a chain of
 * fields closed by an end. An unknown stands for a term from outside every
 * binder above it, so its value is raised there. The text of an unknown is
 * its value as it stands, so those binders catch the variables it mentions. */
typedef enum {
    TREE_ATOM, TREE_VARIABLE, TREE_UNKNOWN, TREE_TEXT, TREE_LAMBDA, TREE_APPLY, TREE_FIELD, TREE_END
} TreeKind;

typedef struct Tree Tree;
struct Tree { TreeKind kind; uint32_t index; const Tree *left, *right; };

enum {
    TREES = 1 << 18, NORMAL_TREES = 1 << 13, BINDERS = 3, ARGUMENTS = 16, OLD_UNKNOWNS = 4, ALL_UNKNOWNS = 64,
    FUEL = 5000   /* far more than any answer here needs */
};
static Tree tree_room[TREES];
static size_t trees, tree_limit = TREES;

/* A reduction that reaches its limit gets an end for every further tree, so
 * a term without a normal form is given up after finitely many steps. */
static const Tree *tree(TreeKind kind, uint32_t index, const Tree *left, const Tree *right) {
    static const Tree end = {TREE_END, 0, NULL, NULL};
    if (trees == tree_limit) {
        assert(trees < TREES);
        return &end;
    }
    tree_room[trees] = (Tree){kind, index, left, right};
    return &tree_room[trees++];
}

static const Tree *leaf(TreeKind kind, uint32_t index) { return tree(kind, index, NULL, NULL); }
static const Tree *variable(uint32_t index) { return leaf(TREE_VARIABLE, index); }
static const Tree *lambda(const Tree *body) { return tree(TREE_LAMBDA, 0, body, NULL); }
static const Tree *apply(const Tree *f, const Tree *a) { return tree(TREE_APPLY, 0, f, a); }
static const Tree *field(const Tree *first, const Tree *rest) { return tree(TREE_FIELD, 0, first, rest); }

/* The term below `amount` more binders. Variables under `inside` are bound within it. */
static const Tree *raised(const Tree *t, uint32_t amount, uint32_t inside) {
    switch (t->kind) {
    case TREE_VARIABLE: return t->index < inside ? t : variable(t->index + amount);
    case TREE_LAMBDA: return lambda(raised(t->left, amount, inside + 1));
    case TREE_APPLY: case TREE_FIELD:
        return tree(t->kind, 0, raised(t->left, amount, inside), raised(t->right, amount, inside));
    default: return t;
    }
}

/* An abstraction's body at an argument. Its own variable is `depth`; those
 * further out lose one binder. */
static const Tree *substitute(const Tree *t, const Tree *argument, uint32_t depth) {
    switch (t->kind) {
    case TREE_VARIABLE:
        return t->index < depth ? t : t->index > depth ? variable(t->index - 1) : raised(argument, depth, 0);
    case TREE_LAMBDA: return lambda(substitute(t->left, argument, depth + 1));
    case TREE_APPLY: case TREE_FIELD:
        return tree(t->kind, 0, substitute(t->left, argument, depth), substitute(t->right, argument, depth));
    default: return t;
    }
}

/* The term, `depth` binders down, with every unknown replaced by its value. */
static const Tree *instance(const Tree *t, const Tree *const *value, uint32_t depth) {
    switch (t->kind) {
    case TREE_UNKNOWN: return raised(value[t->index], depth, 0);
    case TREE_TEXT: return value[t->index];
    case TREE_LAMBDA: return lambda(instance(t->left, value, depth + 1));
    case TREE_APPLY: case TREE_FIELD:
        return tree(t->kind, 0, instance(t->left, value, depth), instance(t->right, value, depth));
    default: return t;
    }
}

static bool uses(const Tree *t, uint32_t bound) {
    if (t->kind == TREE_VARIABLE) return t->index == bound;
    return (t->left && uses(t->left, bound + (t->kind == TREE_LAMBDA))) || (t->right && uses(t->right, bound));
}

static const Tree *reduced(const Tree *t, bool every);

/* The leftmost outermost redex is contracted first. This finds the normal
 * form wherever there is one. With `every`, an argument that is dropped is
 * reduced before, and this ends only where every order of reduction ends. */
static const Tree *head_reduced(const Tree *t, bool every) {
    while (t->kind == TREE_APPLY) {
        const Tree *f = head_reduced(t->left, every);
        if (f->kind != TREE_LAMBDA) return apply(f, t->right);
        if (every && !uses(f->left, 0)) reduced(t->right, every);
        t = substitute(f->left, t->right, 0);
    }
    return t;
}

static const Tree *reduced(const Tree *t, bool every) {
    t = head_reduced(t, every);
    return t->left ? tree(t->kind, 0, reduced(t->left, every), t->right ? reduced(t->right, every) : NULL) : t;
}

/* Null when the reduction reached its limit. */
static const Tree *limited(const Tree *t, bool every) {
    assert(trees + NORMAL_TREES < TREES);
    tree_limit = trees + NORMAL_TREES;
    t = reduced(t, every);
    bool found = trees < tree_limit;
    tree_limit = TREES;
    return found ? t : NULL;
}

static const Tree *normal(const Tree *t) { return limited(t, false); }
static const Tree *normal_instance(const Tree *t, const Tree *const *value) {
    return normal(instance(t, value, 0));
}

/* Whether every order of reduction ends. */
static bool ends(const Tree *t) {
    size_t mark = trees;
    bool found = limited(t, true) != NULL;
    trees = mark;
    return found;
}

static bool same_tree(const Tree *a, const Tree *b) {
    return a && b && a->kind == b->kind && a->index == b->index && (!a->left || same_tree(a->left, b->left)) &&
           (!a->right || same_tree(a->right, b->right));
}

static const Tree *read_tree(const TcTerms *terms, TcTerm term) {
    TcKind kind = tc_kind(terms, term);
    if (kind == TC_UNKNOWN || kind == TC_LOCAL) return leaf(TREE_UNKNOWN, tc_index(terms, term));
    if (kind != TC_EXPRESSION) return leaf(TREE_ATOM, term);
    uint32_t count = tc_length(terms, term);
    const Tree *t = leaf(TREE_END, 0);
    if (!count || tc_kind(terms, tc_item(terms, term, 0)) != TC_BINDING) {
        while (count) t = field(read_tree(terms, tc_item(terms, term, --count)), t);
        return t;
    }
    int64_t operation = tc_value(terms, tc_item(terms, term, 0));
    if (operation == TC_BINDER_NAME) return leaf(TREE_ATOM, term);
    if (operation == TC_BINDER_INDEX) return variable((uint32_t)tc_value(terms, tc_item(terms, term, 1)));
    t = read_tree(terms, tc_item(terms, term, 1));
    if (operation == TC_BINDER_LAMBDA) return lambda(t);
    if (operation == TC_BINDER_TEXT) return t->kind == TREE_UNKNOWN ? leaf(TREE_TEXT, t->index) : t;
    assert(operation == TC_BINDER_APPLY);
    for (uint32_t i = 2; i < count; ++i) t = apply(t, read_tree(terms, tc_item(terms, term, i)));
    return t;
}

static TcTerm written[TREES];   /* the parts written so far of the terms being written */
static size_t writing;
static TcTerm write_tree(TcTerms *terms, const Tree *t, bool rule);

/* The function of an application and all its arguments, in order. */
static void write_application(TcTerms *terms, const Tree *t, bool rule) {
    if (t->kind == TREE_APPLY) {
        write_application(terms, t->left, rule);
        t = t->right;
    }
    TcTerm part = write_tree(terms, t, rule);
    written[writing++] = part;
}

/* An unknown is written as a rule's local in the terms of a rule. */
static TcTerm write_tree(TcTerms *terms, const Tree *t, bool rule) {
    size_t first = writing;
    TcTerm part;
    switch (t->kind) {
    case TREE_ATOM: return t->index;
    case TREE_UNKNOWN: return rule ? tc_local(terms, t->index) : tc_unknown(terms, t->index);
    case TREE_TEXT:
        part = rule ? tc_local(terms, t->index) : tc_unknown(terms, t->index);
        return tc_binding_form(terms, TC_BINDER_TEXT, &part, 1);
    case TREE_VARIABLE:
        part = tc_integer(terms, t->index);
        return tc_binding_form(terms, TC_BINDER_INDEX, &part, 1);
    case TREE_LAMBDA:
        part = write_tree(terms, t->left, rule);
        return tc_binding_form(terms, TC_BINDER_LAMBDA, &part, 1);
    case TREE_APPLY:
        write_application(terms, t, rule);
        part = tc_binding_form(terms, TC_BINDER_APPLY, written + first, (uint32_t)(writing - first));
        break;
    default:
        for (; t->kind == TREE_FIELD; t = t->right) {
            part = write_tree(terms, t->left, rule);
            written[writing++] = part;
        }
        part = tc_expression(terms, written + first, (uint32_t)(writing - first));
    }
    writing = first;
    return part;
}

/* The function whose value at the distinct variables `argument` is t, or
 * null when t mentions another variable bound within the outer `depth`. */
static const Tree *abstracted(const Tree *t, const uint32_t *argument, uint32_t count, uint32_t depth,
                              uint32_t inside) {
    const Tree *left = t->left, *right = t->right;
    if (t->kind == TREE_VARIABLE && t->index >= inside) {
        uint32_t outer = t->index - inside;
        if (outer >= depth) return variable(outer - depth + count + inside);
        for (uint32_t i = 0; i < count; ++i)
            if (argument[i] == outer) return variable(inside + count - 1 - i);
        return NULL;
    }
    uint32_t below = inside + (t->kind == TREE_LAMBDA);
    if (left && !(left = abstracted(left, argument, count, depth, below))) return NULL;
    if (right && !(right = abstracted(right, argument, count, depth, inside))) return NULL;
    return left ? tree(t->kind, 0, left, right) : t;
}

static const Tree *function_of(const Tree *t, const uint32_t *argument, uint32_t count, uint32_t depth) {
    t = abstracted(t, argument, count, depth, 0);
    for (uint32_t i = 0; t && i < count; ++i) t = lambda(t);
    return t;
}

/* Reads off the values that turn a normal pattern into a normal term. Text
 * and an unknown at `most` distinct variables or fewer determine the value;
 * other occurrences are left to a check of the whole instance. With eta, f
 * and x. f x agree. */
static bool read_values(const Tree *pattern, const Tree *t, uint32_t depth, uint32_t most, bool eta,
                        const Tree **value) {
    uint32_t argument[ARGUMENTS] = {0}, count = 0;
    bool distinct = true;
    const Tree *head = pattern;
    for (; head->kind == TREE_APPLY; head = head->left) ++count;
    if (head->kind == TREE_UNKNOWN) {
        assert(head->index < ALL_UNKNOWNS && count < ARGUMENTS);
        for (uint32_t i = count; i; --i, pattern = pattern->left) {
            const Tree *a = pattern->right;
            distinct = distinct && a->kind == TREE_VARIABLE && a->index < depth;
            argument[i - 1] = a->index;
            for (uint32_t j = i; j < count; ++j) distinct = distinct && argument[j] != argument[i - 1];
        }
        if (value[head->index] || !distinct || count > most) return true;
        return (value[head->index] = function_of(t, argument, count, depth)) != NULL;
    }
    if (head->kind == TREE_TEXT) {
        if (!count && !value[head->index]) value[head->index] = t;
        return true;
    }
    if (eta && pattern->kind != t->kind && (pattern->kind == TREE_LAMBDA || t->kind == TREE_LAMBDA)) {
        if (t->kind != TREE_LAMBDA) t = lambda(apply(raised(t, 1, 0), variable(0)));
        else pattern = lambda(apply(raised(pattern, 1, 0), variable(0)));
    }
    return pattern->kind == t->kind && pattern->index == t->index &&
           (!pattern->left ||
            read_values(pattern->left, t->left, depth + (t->kind == TREE_LAMBDA), most, eta, value)) &&
           (!pattern->right || read_values(pattern->right, t->right, depth, most, eta, value));
}

/* Whether some value has fewer binders in front than the answer. An unknown
 * applied to n variables determines a function of n arguments, and beta
 * alone tells c from x. c x. So such values are compared up to eta. */
static bool has_fewer_binders(const Tree *const *value, const Tree *const *answer, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        const Tree *v = value[i], *a = answer[i];
        for (; v->kind == TREE_LAMBDA && a->kind == TREE_LAMBDA; v = v->left) a = a->left;
        if (a->kind == TREE_LAMBDA) return true;
    }
    return false;
}

/* ---- Random equations --------------------------------------------------
 * The sequence is fixed and does not depend on the answers, so every failure
 * can be repeated. */
static uint64_t random_state;
static uint32_t draw(uint32_t below) {
    random_state = random_state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return (uint32_t)(random_state >> 33) % below;
}

/* Two sides and, where one is known, values that make them one term. */
typedef struct {
    const Tree *left, *right;
    const Tree *value[OLD_UNKNOWNS];
    uint32_t arity[OLD_UNKNOWNS];   /* the arguments each unknown is given */
    uint32_t caught[OLD_UNKNOWNS];  /* binders its text needs above it, if it is used as text */
    uint32_t unknowns;
    uint32_t outside;   /* variables whose binders are outside the equation */
    bool patterns;      /* unknowns are applied to distinct variables only */
    bool solvable;      /* by these values */
    bool impossible;    /* there are no such values */
} Equation;

static TcTerm random_atoms[9];

static void open_atoms(TcTerms *terms) {
    TcTerm zero = tc_integer(terms, 0), two = tc_integer(terms, 2);
    const TcTerm atoms[] = {
        atom(terms, "f"), atom(terms, "g"), tc_string(terms, "f", 1), zero, tc_integer(terms, -7),
        tc_number(terms, "36893488147419103232", 20), tc_number(terms, "-36893488147419103232", 21),
        tc_binding_form(terms, TC_BINDER_NAME, &zero, 1), tc_binding_form(terms, TC_BINDER_NAME, &two, 1)};
    memcpy(random_atoms, atoms, sizeof(atoms));
}

static const Tree *random_leaf(const Equation *e, uint32_t depth) {
    if (depth + e->outside && draw(2)) return variable(draw(depth + e->outside));
    return leaf(TREE_ATOM, random_atoms[draw(3) ? draw(2) : draw(9)]);
}

static const Tree *random_term(const Equation *e, uint32_t depth, uint32_t height);

/* An occurrence of an unknown, mostly with its usual number of arguments. */
static const Tree *random_use(const Equation *e, uint32_t unknown, uint32_t depth, uint32_t height) {
    const Tree *t = leaf(e->caught[unknown] && draw(4) ? TREE_TEXT : TREE_UNKNOWN, unknown);
    if (e->patterns && e->caught[unknown] && draw(4)) return leaf(TREE_TEXT, unknown);
    uint32_t used = 0, count = draw(6) ? e->arity[unknown] : draw(BINDERS);
    if (e->patterns && count > depth) count = depth;
    for (uint32_t i = 0; i < count; ++i) {
        const Tree *argument;
        if (e->patterns || (depth && draw(3))) {
            uint32_t v = draw(depth);
            while (e->patterns && used >> v & 1) v = (v + 1) % depth;
            used |= 1u << v;
            argument = variable(v);
        } else {
            argument = random_term(e, depth, height ? height - 1 : 0);
        }
        t = apply(t, argument);
    }
    return t;
}

static bool usable(const Equation *e, uint32_t unknown, uint32_t depth) {
    return e->caught[unknown] <= depth && (!e->patterns || e->arity[unknown] <= depth);
}

static const Tree *random_term(const Equation *e, uint32_t depth, uint32_t height) {
    if (e->unknowns && draw(3) == 0) {
        uint32_t unknown = draw(e->unknowns);
        if (usable(e, unknown, depth)) return random_use(e, unknown, depth, height);
    }
    uint32_t choice = height ? draw(8) : 0;
    if (choice < 2) return random_leaf(e, depth);
    if (choice < 4 && depth < BINDERS) return lambda(random_term(e, depth + 1, height - 1));
    if (choice < 5) {
        const Tree *f = e->patterns ? random_leaf(e, depth) : random_term(e, depth, height - 1);
        return apply(f, random_term(e, depth, height - 1));
    }
    const Tree *t = leaf(TREE_END, 0);
    for (uint32_t i = draw(4); i; --i) t = field(random_term(e, depth, height - 1), t);
    return t;
}

/* Another term with the same instance: a part of it may become an unknown,
 * one in use where its value fits, or a new one. */
static const Tree *take_out(Equation *e, const Tree *t, uint32_t depth, bool part) {
    if (part && depth <= BINDERS && !draw(4)) {
        uint32_t unknown = draw(e->unknowns + 1), argument[BINDERS] = {0, 1, 2};
        if (unknown < e->unknowns) {
            if (usable(e, unknown, depth)) {
                const Tree *use = random_use(e, unknown, depth, 1);
                if (same_tree(normal(instance(use, e->value, depth)), t)) return use;
            }
        } else if (unknown < OLD_UNKNOWNS) {
            for (uint32_t i = depth; i > 1; --i) {
                uint32_t j = draw(i), swap = argument[i - 1];
                argument[i - 1] = argument[j];
                argument[j] = swap;
            }
            bool text = depth && !draw(4);
            uint32_t count = text ? 0 : draw(depth + 1);
            const Tree *f = text ? t : function_of(t, argument, count, depth);
            if (f) {
                e->value[unknown] = f;
                e->arity[unknown] = count;
                e->caught[unknown] = text ? depth : 0;
                ++e->unknowns;
                const Tree *use = leaf(text ? TREE_TEXT : TREE_UNKNOWN, unknown);
                for (uint32_t i = 0; i < count; ++i) use = apply(use, variable(argument[i]));
                return use;
            }
        }
    }
    if (t->kind == TREE_LAMBDA) return lambda(take_out(e, t->left, depth + 1, true));
    if (t->kind == TREE_APPLY)
        return apply(take_out(e, t->left, depth, !e->patterns), take_out(e, t->right, depth, true));
    if (t->kind == TREE_FIELD)
        return field(take_out(e, t->left, depth, true), take_out(e, t->right, depth, false));
    return t;
}

static bool has_redex(const Tree *t) {
    return (t->kind == TREE_APPLY && t->left->kind == TREE_LAMBDA) || (t->left && has_redex(t->left)) ||
           (t->right && has_redex(t->right));
}

static bool has(const Tree *t, TreeKind kind) {
    return t->kind == kind || (t->left && has(t->left, kind)) || (t->right && has(t->right, kind));
}

/* The term with a part s written as (x. x) s, or as (x. s) a where s does
 * not need x, so that a may even have no normal form. Text would be caught
 * by the new binder. */
static const Tree *expanded(const Equation *e, const Tree *t, uint32_t depth, bool part) {
    if (part && (!t->left || !draw(3))) {
        if (draw(2) || has(t, TREE_TEXT)) return apply(lambda(variable(0)), t);
        const Tree *twice = lambda(apply(variable(0), variable(0)));
        return apply(lambda(raised(t, 1, 0)), draw(16) ? random_leaf(e, depth) : apply(twice, twice));
    }
    if (!t->left) return t;
    if (t->right && draw(2))
        return tree(t->kind, 0, t->left, expanded(e, t->right, depth, t->kind == TREE_APPLY));
    return tree(t->kind, 0, expanded(e, t->left, depth + (t->kind == TREE_LAMBDA), true), t->right);
}

/* The term with the leaf at the end of a random path drawn again, or put
 * into a tuple of its own. */
static const Tree *change(const Equation *e, const Tree *t, uint32_t depth) {
    if (t->kind == TREE_LAMBDA) return lambda(change(e, t->left, depth + 1));
    if (t->kind != TREE_APPLY && t->kind != TREE_FIELD)
        return draw(3) ? random_leaf(e, depth) : field(t, leaf(TREE_END, 0));
    if (draw(2) || t->right->kind == TREE_END) return tree(t->kind, 0, change(e, t->left, depth), t->right);
    return tree(t->kind, 0, t->left, change(e, t->right, depth));
}

/* A value for an unknown given `arity` arguments. Some have fewer binders. */
static const Tree *random_value(uint32_t outside, uint32_t arity, uint32_t caught) {
    const Equation none = {.outside = outside};
    if (arity && !draw(5)) --arity;
    const Tree *t = normal_instance(random_term(&none, arity + caught, 2), NULL);
    if (!t) t = random_leaf(&none, 0);
    while (arity--) t = lambda(t);
    return t;
}

/* False when the draw has no normal form. */
static bool random_equation(Equation *e) {
    *e = (Equation){.unknowns = 1 + draw(3), .outside = !draw(3), .patterns = draw(3) != 0, .solvable = true};
    for (uint32_t i = 0; i < e->unknowns; ++i) {
        e->caught[i] = draw(3) ? 0 : 1 + draw(2);
        e->arity[i] = e->caught[i] && draw(4) ? 0 : draw(3);
        e->value[i] = random_value(e->outside, e->arity[i], e->caught[i]);
    }
    uint32_t binders = draw(BINDERS + 1);
    do e->left = random_term(e, binders, 4); while (!e->left->left && draw(8));
    while (binders--) e->left = lambda(e->left);
    const Tree *common = normal_instance(e->left, e->value);
    if (!common) return false;
    switch (draw(5)) {
    case 0: e->right = common; break;
    case 1: e->right = instance(e->left, e->value, 0); break;
    case 2: e->right = expanded(e, e->left, 0, true); break;
    default: e->right = take_out(e, common, 0, false);
    }
    if (!draw(3)) {
        e->right = change(e, e->right, 0);
        const Tree *l = normal_instance(e->left, e->value), *r = normal_instance(e->right, e->value);
        if (!l || !r) return false;
        e->solvable = same_tree(l, r);
    }
    return true;
}

/* ---- The laws ----------------------------------------------------------- */

/* Unknowns that could be anything: each is a constant of its own next to
 * every variable a binder above it could catch. Two terms agree at every
 * value of their unknowns exactly when they agree at these values. */
static void free_values(TcTerms *terms, const Tree **value, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        const Tree *t = leaf(TREE_END, 0);
        for (uint32_t v = 0; v <= BINDERS; ++v) t = field(variable(v), t);
        value[i] = field(leaf(TREE_ATOM, tc_unknown(terms, i)), t);
    }
}

static bool mentions_outside(const Tree *t, uint32_t depth) {
    if (t->kind == TREE_VARIABLE) return t->index >= depth;
    return (t->left && mentions_outside(t->left, depth + (t->kind == TREE_LAMBDA))) ||
           (t->right && mentions_outside(t->right, depth));
}

/* A pattern: each unknown is applied to distinct variables bound within the
 * term, always to the same number, or is text, always below the same number
 * of binders. `used` keeps which. With text only unknowns are applied. */
static bool is_pattern(const Tree *t, uint32_t depth, bool text, uint32_t *used) {
    const Tree *head = t;
    uint32_t use = 1, seen = 0;
    for (; head->kind == TREE_APPLY; head = head->left) ++use;
    if (head->kind != TREE_UNKNOWN && head->kind != TREE_TEXT)
        return !(text && t->kind == TREE_APPLY) &&
               (!t->left || is_pattern(t->left, depth + (t->kind == TREE_LAMBDA), text, used)) &&
               (!t->right || is_pattern(t->right, depth, text, used));
    if (head->kind == TREE_TEXT) {
        if (!text || t != head) return false;
        use = ALL_UNKNOWNS + depth;
    }
    for (; t->kind == TREE_APPLY; t = t->left) {
        uint32_t v = t->right->index;
        if (t->right->kind != TREE_VARIABLE || v >= depth || v >= 32 || seen >> v & 1) return false;
        seen |= 1u << v;
    }
    if (!used[head->index]) used[head->index] = use;
    return used[head->index] == use;
}

/* A pattern and a term without unknowns. */
static bool is_match(const Tree *pattern, const Tree *t) {
    uint32_t used[OLD_UNKNOWNS] = {0};
    bool text = has(pattern, TREE_TEXT);
    if (has(t, TREE_UNKNOWN) || has(t, TREE_TEXT) || (text && has_redex(pattern))) return false;
    pattern = normal(pattern);
    return pattern && normal(t) && is_pattern(pattern, 0, text, used);
}

/* Whether an unknown on one side faces an unknown on the other. */
static bool unknowns_meet(const Tree *a, const Tree *b) {
    const Tree *f = a, *g = b;
    while (f->kind == TREE_APPLY) f = f->left;
    while (g->kind == TREE_APPLY) g = g->left;
    if (f->kind == TREE_UNKNOWN || g->kind == TREE_UNKNOWN) return f->kind == g->kind;
    return a->kind == b->kind && ((a->left && unknowns_meet(a->left, b->left)) ||
                                  (a->right && unknowns_meet(a->right, b->right)));
}

/* Two patterns without text whose unknowns are determined one after another:
 * they have no arguments or, with `applied`, there is only one and it never
 * faces itself. */
static bool are_determined(const Tree *left, const Tree *right, bool applied) {
    uint32_t used[OLD_UNKNOWNS] = {0}, unknowns = 0, most = 1;
    if (has(left, TREE_TEXT) || has(right, TREE_TEXT)) return false;
    left = normal(left);
    right = normal(right);
    if (!left || !right || !is_pattern(left, 0, false, used) || !is_pattern(right, 0, false, used)) return false;
    for (uint32_t i = 0; i < OLD_UNKNOWNS; ++i) {
        unknowns += used[i] > 0;
        most = used[i] > most ? used[i] : most;
    }
    return most == 1 || (applied && unknowns == 1 && !unknowns_meet(left, right));
}

/* Equations with one most general solution or none, which can be found.
 * Text is matched on the left. */
static bool is_decidable(const Tree *left, const Tree *right) {
    return (is_match(left, right) && !(has(left, TREE_TEXT) && mentions_outside(right, 0))) ||
           (is_match(right, left) && !has(right, TREE_TEXT)) || are_determined(left, right, true);
}

/* Whether these values make the two sides one term. */
static bool solves(const Equation *e, const Tree *const *value) {
    const Tree *l = normal_instance(e->left, value), *r = normal_instance(e->right, value);
    return l && r && same_tree(l, r);
}

/* A match has at most one solution, up to eta: every place determines its
 * unknown, and no other place gives it fewer arguments. */
static void find_match(Equation *e) {
    for (int turn = 0; turn < 2; ++turn) {
        const Tree *pattern = turn ? e->right : e->left, *t = turn ? e->left : e->right;
        const Tree *value[OLD_UNKNOWNS] = {NULL};
        if (e->solvable || !is_match(pattern, t)) continue;
        bool fits = read_values(normal(pattern), normal(t), 0, ARGUMENTS, false, value);
        for (uint32_t i = 0; i < e->unknowns; ++i)
            if (!value[i]) value[i] = e->value[i];
        e->solvable = fits && solves(e, value);
        e->impossible = !e->solvable;
        if (e->solvable) memcpy(e->value, value, sizeof(value));
    }
}

/* An answer is most general when the known values are an instance of it. */
static void check_most_general(const Equation *e, const Tree *const *answer) {
    const Tree *rest[ALL_UNKNOWNS] = {NULL};
    bool eta = has_fewer_binders(e->value, answer, e->unknowns);
    /* Where an unknown has the fewest arguments, it is determined best. */
    for (uint32_t most = 0; most < ARGUMENTS; ++most)
        for (uint32_t i = 0; i < e->unknowns; ++i)
            assert(read_values(answer[i], e->value[i], 0, most, eta, rest));
    for (uint32_t i = 0; i < ALL_UNKNOWNS; ++i)
        if (!rest[i]) rest[i] = leaf(TREE_END, 0);
    for (uint32_t i = 0; i < e->unknowns; ++i) {
        const Tree *t = normal_instance(answer[i], rest);
        assert(t && read_values(t, e->value[i], 0, 0, eta, rest));
    }
}

static TcScopedVerdict ask(TcTerms *terms, TcScopedRequest request, TcTerm left, TcTerm right,
                           uint32_t unknowns, uint64_t fuel, TcTerm *values, uint32_t *total) {
    *total = unknowns;
    TcScopedVerdict verdict = tc_scoped_request(terms, request, left, right, unknowns, values, total, &fuel);
    assert(verdict != TC_SCOPED_NO_MEMORY);
    return verdict;
}

/* Solving. An admitted answer makes the two sides one term, whatever its
 * remaining unknowns stand for, and it is most general. A refusal means
 * that no values do. The fuel may run out only where some order of reduction
 * does not end. */
static TcScopedVerdict check_solve(TcTerms *terms, const Equation *e) {
    TcTerm values[OLD_UNKNOWNS] = {0};
    uint32_t total;
    TcScopedVerdict verdict = ask(terms, TC_SCOPED_SOLVE, write_tree(terms, e->left, false),
                                  write_tree(terms, e->right, false), e->unknowns, FUEL, values, &total);
    if (verdict == TC_SCOPED_ADMITTED) {
        const Tree *answer[OLD_UNKNOWNS], *closed[OLD_UNKNOWNS], *any[ALL_UNKNOWNS] = {NULL};
        assert(total <= ALL_UNKNOWNS);
        free_values(terms, any, total);
        for (uint32_t i = 0; i < e->unknowns; ++i) {
            answer[i] = read_tree(terms, values[i]);
            closed[i] = instance(answer[i], any, 0);
        }
        assert(solves(e, closed));
        if (e->solvable) check_most_general(e, answer);
    } else if (verdict == TC_SCOPED_REFUSED) {
        assert(!e->solvable);
    } else if (verdict == TC_SCOPED_UNDECIDED || (ends(e->left) && ends(e->right))) {
        assert(!is_decidable(e->left, e->right));
    }
    return verdict;
}

/* Values that might solve an equation without a known solution: parts of its
 * sides, with some binders in front. */
static const Tree *likely_value(const Equation *e) {
    const Tree *t = draw(2) ? e->left : e->right, *closed[OLD_UNKNOWNS];
    for (uint32_t steps = draw(6); steps && t->left; --steps)
        t = draw(2) && t->right && t->right->kind != TREE_END ? t->right : t->left;
    if (t->kind == TREE_END || draw(3) == 0) t = random_leaf(e, BINDERS);
    for (uint32_t i = draw(3); i; --i) t = lambda(t);
    for (uint32_t i = 0; i < OLD_UNKNOWNS; ++i) closed[i] = random_leaf(e, 0);
    return instance(t, closed, 0);
}

/* Equal means one term at all values of the unknowns, different means one
 * term at none. A refusal says that the opposite happens at some values.
 * Whether two terms are equal is always decided where there is no text, and
 * whether they are different where no unknown has an argument either. The
 * fuel may run out only where some order of reduction does not end. */
static void check_comparison(TcTerms *terms, const Equation *e, TcScopedVerdict solved) {
    TcTerm left = write_tree(terms, e->left, false), right = write_tree(terms, e->right, false), none;
    uint32_t total;
    const Tree *any[OLD_UNKNOWNS];
    free_values(terms, any, e->unknowns);
    bool agree = solves(e, any);
    TcScopedVerdict equal = ask(terms, TC_SCOPED_EQUAL, left, right, e->unknowns, FUEL, &none, &total);
    TcScopedVerdict different =
        ask(terms, TC_SCOPED_DIFFERENT, left, right, e->unknowns, FUEL, &none, &total);
    if (equal == TC_SCOPED_ADMITTED) assert(agree);
    if (equal == TC_SCOPED_REFUSED) assert(!agree);
    if (different == TC_SCOPED_ADMITTED) assert(!e->solvable && solved != TC_SCOPED_ADMITTED);
    if (different == TC_SCOPED_REFUSED) assert(!e->impossible && solved != TC_SCOPED_REFUSED);
    if (equal == TC_SCOPED_UNDECIDED) assert(has(e->left, TREE_TEXT) || has(e->right, TREE_TEXT));
    if (different == TC_SCOPED_UNDECIDED) assert(!are_determined(e->left, e->right, false));
    if (equal == TC_SCOPED_EXHAUSTED || different == TC_SCOPED_EXHAUSTED)
        assert(!ends(e->left) || !ends(e->right));
    if (different != TC_SCOPED_ADMITTED && solved != TC_SCOPED_REFUSED) return;
    size_t mark = trees;
    for (int i = 0; i < 8; ++i, trees = mark) {
        const Tree *value[OLD_UNKNOWNS];
        for (uint32_t j = 0; j < e->unknowns; ++j) value[j] = likely_value(e);
        assert(!solves(e, value));
    }
}

/* Closed terms are equal or different. The fuel may run out only where some
 * order of reduction does not end. */
static void check_closed_comparison(TcTerms *terms, const Equation *e) {
    const Tree *l = instance(e->left, e->value, 0), *r = instance(e->right, e->value, 0);
    const Tree *left_normal = normal_instance(l, NULL), *right_normal = normal_instance(r, NULL);
    if (!left_normal || !right_normal) return;
    TcTerm left = write_tree(terms, l, false), right = write_tree(terms, r, false), none;
    uint32_t total;
    bool same = same_tree(left_normal, right_normal), due = ends(l) && ends(r);
    TcScopedVerdict equal = ask(terms, TC_SCOPED_EQUAL, left, right, 0, FUEL, &none, &total);
    TcScopedVerdict different = ask(terms, TC_SCOPED_DIFFERENT, left, right, 0, FUEL, &none, &total);
    if (due || equal != TC_SCOPED_EXHAUSTED)
        assert(equal == (same ? TC_SCOPED_ADMITTED : TC_SCOPED_REFUSED));
    if (due || different != TC_SCOPED_EXHAUSTED)
        assert(different == (same ? TC_SCOPED_REFUSED : TC_SCOPED_ADMITTED));
}

/* What is written is a normal form, and it is the term's at all values. A
 * term without text is written, with its unknowns if it has any, provided
 * that it has a normal form and no variable is left without a binder. Text
 * matters only where the normal form still has it. */
static void check_normal_form(TcTerms *terms, const Tree *t, uint32_t unknowns) {
    TcTerm value = 0, same = 0, term = write_tree(terms, t, false);
    uint32_t total;
    TcScopedVerdict made = ask(terms, TC_SCOPED_MAKE, term, 0, unknowns, FUEL, &same, &total);
    TcScopedVerdict verdict = ask(terms, TC_SCOPED_NORMALIZE, term, 0, unknowns, FUEL, &value, &total);
    if (verdict == TC_SCOPED_ADMITTED) assert(!has_redex(read_tree(terms, value)));
    const Tree *expected = normal(t), *any[ALL_UNKNOWNS];
    if (!expected) return;
    /* To make the term is the same, but a variable without a binder refuses
     * it only if functions that use no argument leave that variable too. */
    assert(made == verdict || (verdict == TC_SCOPED_REFUSED && made == TC_SCOPED_UNDECIDED));
    if (made == TC_SCOPED_ADMITTED) assert(same == value);
    if (made == TC_SCOPED_REFUSED && !has(expected, TREE_TEXT)) {
        const Tree *constant = leaf(TREE_ATOM, atom(terms, "c"));
        for (int i = 0; i < ARGUMENTS; ++i) constant = lambda(constant);
        for (uint32_t i = 0; i < ALL_UNKNOWNS; ++i) any[i] = constant;
        assert(mentions_outside(normal_instance(t, any), 0));
    }
    if (has(t, TREE_TEXT)) {
        if (verdict == TC_SCOPED_REFUSED) assert(has(expected, TREE_TEXT) || mentions_outside(expected, 0));
        if (verdict != TC_SCOPED_ADMITTED) return;
        assert(total <= ALL_UNKNOWNS);
        free_values(terms, any, total);
        assert(same_tree(normal_instance(read_tree(terms, value), any), normal_instance(t, any)));
        return;
    }
    if (verdict != TC_SCOPED_EXHAUSTED || ends(t))
        assert(verdict == (mentions_outside(expected, 0) ? TC_SCOPED_REFUSED : TC_SCOPED_ADMITTED));
    if (verdict == TC_SCOPED_ADMITTED) assert(value == write_tree(terms, expected, false));
}

/* Less fuel gives the same answer or none, and no answer changes no value. */
static void check_cuts(TcTerms *terms, const Equation *e, TcScopedRequest request) {
    const uint64_t cuts[] = {1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32};
    TcTerm left = write_tree(terms, e->left, false);
    TcTerm right = request == TC_SCOPED_NORMALIZE ? 0 : write_tree(terms, e->right, false);
    TcTerm full[OLD_UNKNOWNS] = {0};
    uint32_t total, less, answers = request == TC_SCOPED_SOLVE ? e->unknowns : request == TC_SCOPED_NORMALIZE;
    TcScopedVerdict verdict = ask(terms, request, left, right, e->unknowns, FUEL, full, &total);
    for (size_t i = 0; i < sizeof(cuts) / sizeof(*cuts); ++i) {
        TcTerm values[OLD_UNKNOWNS];
        for (uint32_t j = 0; j < OLD_UNKNOWNS; ++j) values[j] = random_atoms[j];
        TcScopedVerdict cut = ask(terms, request, left, right, e->unknowns, cuts[i], values, &less);
        assert(cut == verdict || cut == TC_SCOPED_EXHAUSTED);
        if (cut == TC_SCOPED_ADMITTED)
            assert(less == total && !memcmp(values, full, answers * sizeof(*values)));
        for (uint32_t j = cut == TC_SCOPED_ADMITTED ? answers : 0; j < OLD_UNKNOWNS; ++j)
            assert(values[j] == random_atoms[j]);
    }
}

static bool mentions(const Tree *t, uint32_t unknown) {
    if (t->kind == TREE_UNKNOWN || t->kind == TREE_TEXT) return t->index == unknown;
    return (t->left && mentions(t->left, unknown)) || (t->right && mentions(t->right, unknown));
}

/* An atom made shows what each unknown that the patterns mention stands for,
 * next to a template. These values turn the patterns into the atoms they
 * fit, and the template into the atom made. For patterns in the narrow
 * sense they are the known ones. */
static void check_made(TcTerms *terms, const Equation *use, const Tree *template, TcTerm made) {
    const Tree *t = read_tree(terms, made), *value[OLD_UNKNOWNS], *none[ALL_UNKNOWNS] = {NULL};
    assert(!has_redex(t) && !mentions_outside(t, 0));
    const Tree *shown = template;
    for (uint32_t i = 0; i < use->unknowns; ++i, t = t->right, shown = shown->right) {
        bool known = shown->left->kind == TREE_END;
        value[i] = known ? use->value[i] : t->left;
        for (uint32_t j = 0; !known && j < use->caught[i]; ++j) value[i] = value[i]->left;
    }
    bool eta = has_fewer_binders(use->value, value, use->unknowns);
    for (uint32_t i = 0; i < use->unknowns; ++i)
        assert(!is_decidable(use->left, use->right) || read_values(value[i], use->value[i], 0, 0, eta, none));
    const Tree *fitted = normal_instance(use->left, value), *product = normal_instance(template, value);
    assert(!fitted || same_tree(fitted, use->right));
    assert(!product || made == write_tree(terms, product, false));
}

/* One firing. The rule takes an atom that fits the left side. The right side
 * is not used, or it is a second pattern, for an atom that is taken as well
 * or only read, or it is told equal to that atom. The rule makes nothing of
 * atoms that are no instance, and never an atom with a variable that no
 * binder binds. It may make nothing where the patterns leave text unknown.
 * With less work the step is unfinished or the same. */
typedef enum { ALONE, TAKEN, READ, TOLD, SECONDS } Second;
static void check_firing(TcTerms *terms, const Equation *e, Second second) {
    const Tree *subject = normal_instance(e->solvable ? e->left : e->right, e->value), *end = leaf(TREE_END, 0);
    if (!subject || mentions_outside(subject, 0)) return;
    Equation use = *e;
    use.impossible = e->impossible && second != ALONE;
    use.right = subject;
    if (second != ALONE) {
        use.left = field(e->left, field(e->right, end));
        use.right = field(subject, field(subject, end));
    }
    find_match(&use);
    use.patterns = false;
    use.outside = 0;
    const Tree *left = normal(use.left), *template = random_term(&use, 0, 3);
    if (!left) return;
    for (uint32_t i = 0; i < e->unknowns; ++i)
        if (!mentions(left, i) && mentions(template, i)) return;
    template = field(template, end);
    for (uint32_t i = e->unknowns; i--;) {
        const Tree *t = leaf(e->caught[i] && draw(3) ? TREE_TEXT : TREE_UNKNOWN, i);
        for (uint32_t j = 0; j < e->caught[i]; ++j) t = lambda(t);
        template = field(mentions(left, i) ? t : end, template);
    }
    const Tree *expected = normal_instance(template, use.value), *found[OLD_UNKNOWNS] = {NULL};
    if (!expected) return;
    bool fits = !mentions_outside(expected, 0), pattern = is_decidable(use.left, use.right), open_text = false;
    read_values(left, use.right, 0, ARGUMENTS, false, found);
    for (uint32_t i = 0; i < e->unknowns; ++i) open_text = open_text || (e->caught[i] && !found[i]);
    open_text = open_text && has(template, TREE_TEXT);
    TcTerm first = atom(terms, "first"), other = atom(terms, "second"), right = write_tree(terms, e->right, true);
    TcTerm fitted = write_tree(terms, subject, false), make = write_tree(terms, template, true);
    TcTerm take[] = {tc_expression(terms, (TcTerm[]){first, write_tree(terms, e->left, true)}, 2),
                     tc_expression(terms, (TcTerm[]){other, right}, 2)};
    TcTerm state[] = {tc_expression(terms, (TcTerm[]){first, fitted}, 2),
                      tc_expression(terms, (TcTerm[]){other, fitted}, 2)};
    TcRule rule = {.name = "law", .take = take, .takes = second == TAKEN ? 2 : 1,
                   .read = take + 1, .reads = second == READ,
                   .tell = (TcTerm[]){right, fitted}, .tells = second == TOLD,
                   .make = &make, .makes = 1, .locals = e->unknowns};
    TcProgram *program = tc_program_new(terms);
    assert(program);
    assert(tc_program_add_rule(program, &rule));
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = FUEL};
    size_t atoms = second == TAKEN || second == READ ? 2 : 1, count, less;
    TcOutcomes *moves = tc_successors(program, &step, state, atoms);
    assert(moves);
    if (pattern && ends(instance(use.left, use.value, 0)) && ends(instance(template, use.value, 0)))
        assert(tc_outcomes_finished(moves));
    if (tc_outcomes_finished(moves) && use.solvable && fits && !open_text) assert(tc_outcomes_count(moves) == 1);
    if (use.impossible || (pattern && !fits)) assert(tc_outcomes_count(moves) == 0);
    if (tc_outcomes_count(moves)) {
        const TcTerm *result = tc_outcome_atoms(moves, 0, &count);
        assert(count == 1 + (second == READ));
        bool kept = second == READ && result[0] == state[1];
        if (second == READ) assert(result[!kept] == state[1]);
        check_made(terms, &use, template, result[kept]);
    }
    step.budget = 1 + draw(20);
    TcOutcomes *cut = tc_successors(program, &step, state, atoms);
    assert(cut);
    if (tc_outcomes_finished(cut)) {
        assert(tc_outcomes_finished(moves) && tc_outcomes_count(cut) == tc_outcomes_count(moves));
        for (size_t i = 0; i < tc_outcomes_count(cut); ++i) {
            const TcTerm *full = tc_outcome_atoms(moves, i, &count), *same = tc_outcome_atoms(cut, i, &less);
            assert(less == count && !memcmp(same, full, count * sizeof(*full)));
        }
    }
    tc_outcomes_free(cut);
    tc_outcomes_free(moves);
    tc_program_free(program);
}

/* An equation and the values it was built from meet every law. */
static void check_equation(TcTerms *terms, Equation e) {
    find_match(&e);
    size_t mark = trees;
    for (int turn = 0; turn < 2; ++turn, trees = mark) {
        check_comparison(terms, &e, check_solve(terms, &e));
        check_cuts(terms, &e, (TcScopedRequest)draw(4));
        const Tree *swap = e.left;
        e.left = e.right;
        e.right = swap;
    }
    check_closed_comparison(terms, &e);
    trees = mark;
    const Tree *sides[] = {e.left, e.right, instance(e.left, e.value, 0), instance(e.right, e.value, 0)};
    for (size_t i = 0; i < 4; ++i) {
        check_normal_form(terms, sides[i], e.unknowns);
        if (sides[i]->kind == TREE_LAMBDA) check_normal_form(terms, sides[i]->left, e.unknowns);
    }
    trees = mark;
    check_firing(terms, &e, (Second)draw(SECONDS));
}

/* Reads a term. A dot binds, 0 is the variable of the nearest binder, [f a]
 * an application, (a b) a tuple, ?0 an unknown, #0 its text, f an atom. */
static const Tree *read_text(TcTerms *terms, const char **at) {
    char sign = *(*at)++;
    if (sign == ' ') return read_text(terms, at);
    if (sign == '.') return lambda(read_text(terms, at));
    if (sign == '?' || sign == '#')
        return leaf(sign == '?' ? TREE_UNKNOWN : TREE_TEXT, (uint32_t)(*(*at)++ - '0'));
    if (sign >= '0' && sign <= '9') return variable((uint32_t)(sign - '0'));
    if (sign != '(' && sign != '[') return leaf(TREE_ATOM, tc_symbol(terms, &sign, 1));
    const Tree *part[4] = {NULL}, *t;
    size_t count = 0, i;
    while (**at != ')' && **at != ']') {
        assert(count < 4);
        part[count++] = read_text(terms, at);
    }
    ++*at;
    if (sign == '[') for (t = part[0], i = 1; i < count; ++i) t = apply(t, part[i]);
    else for (t = leaf(TREE_END, 0), i = count; i; --i) t = field(part[i - 1], t);
    return t;
}

/* Equations whose solution is easily missed, and equations without one that
 * seem to have one. Where `decided`, solving has to find that out; elsewhere
 * it may leave the question open. */
static void check_known_equations(void) {
    static const struct { const char *left, *right, *value[3]; bool impossible, decided; } known[] = {
        /* At x both f and x. f x have the value f x. */
        {"(.[?0 0] ?0)", "(.[f 0] f)", {"f"}, false, true},
        {"(..[?1 0] ?0)", "(..[?0 1 0] .f)", {".f", ".[f 0]"}, false, false},
        {"(...[?0 1 0] ?0)", "(...[?0 2 0] .f)", {".f"}, false, false},
        {".([?1 0] [?1 [?0 0]] [?0 0])", ".(.[1 0] .[g 1 0] [g 0])", {"g", "..[1 0]"}, false, false},
        /* An unknown may drop the part that mentions it, or be that part. */
        {"?0", ".[?0 0]", {".0"}, false, false},
        {".[?0 0]", "..[?0 1 0]", {"..1"}, false, false},
        {"..[?0 1 0]", "..[1 [?0 0]]", {".0"}, false, false},
        {".[?0 0]", ".(f [?0 0])", {"f"}, true, true},
        {"?0", "(f ?0)", {"f"}, true, true},
        /* Text and a plain unknown agree at values from outside. */
        {".#0", ".?0", {"f"}, false, false},
        {".#0", ".?1", {"f", "f"}, false, false},
        {".(#2 [?1 0])", ".(?0 ?0)", {"f", ".f", "f"}, false, false},
        {"(?0 .?0)", "(.#1 ..[?2 1 0])", {".f", "f", "..f"}, false, false},
        {"(?0 .?0)", "(.#1 ..1)", {"f", "f"}, true, false},
        /* Text below a binder that a reduction removes. */
        {".[.#0 f]", ".0", {"1"}, false, false},
        {"([.#0 f] [.#0 g])", "(f g)", {"0"}, false, false},
        {"[.#0 f]", "[.#0 g]", {"f"}, false, false},
        {"[.f .#0]", "f", {"0"}, false, true},
        {"[.[0 #0] .g]", "g", {"f"}, false, false},
        {"..[.g (f ?0 ?0)]", ".#0", {".g"}, false, false},
        {".#0", "[.0 ..#0 ?0]", {"f"}, false, false},
        {".#0", ".[.0 #0]", {"0"}, false, false},
        {".[..1 #0]", "..#0", {"g"}, false, false},
        {"(.#0 [..(0 1) .(f #0) .(g #0)])", "(.0 (.(g 0) .(f 0)))", {"0"}, false, false},
        /* Text that meets text, and two demands on one unknown. */
        {"(.#0 .#0)", "(.(g #1) .(g [f 0]))", {"(g [f 0])", "[f 0]"}, false, false},
        {".(#0 #0)", ".(f 0)", {"0"}, true, true},
        {".([?0 0] [?0 0])", ".((f 0) (g 0))", {".(f 0)"}, true, true},
        {".([?0 0] .1)", ".?1", {".f", "f"}, true, true},
        /* Two unknown functions, or two texts, at different arguments: equal arguments would be
         * one answer, and not the most general one. */
        {"[?0 ?1]", "[?2 f]", {".g", "h", ".g"}, false, false},
        {".[#0 ?1]", ".[#2 f]", {".g", "h", ".g"}, false, false},
        {"[.0 ?0 ?1]", "[.0 ?2 f]", {".g", "h", ".g"}, false, false},
        /* A term without a normal form, and one that drops it. */
        {"[.[0 0] .[0 0]]", "f", {NULL}, true, false},
        {"[.f [.[0 0] .[0 0]]]", "f", {NULL}, false, true},
    };
    for (size_t i = 0; i < sizeof(known) / sizeof(*known); ++i) {
        TcTerms *terms = tc_terms_new();
        open_atoms(terms);
        random_state = i;
        trees = 0;
        const char *left = known[i].left, *right = known[i].right;
        Equation e = {.left = read_text(terms, &left), .right = read_text(terms, &right)};
        for (; e.unknowns < 3 && known[i].value[e.unknowns]; ++e.unknowns) {
            const char *value = known[i].value[e.unknowns];
            e.value[e.unknowns] = read_text(terms, &value);
            while (mentions_outside(e.value[e.unknowns], e.caught[e.unknowns])) ++e.caught[e.unknowns];
        }
        e.solvable = solves(&e, e.value);
        e.impossible = known[i].impossible;
        assert(e.solvable != e.impossible);
        Equation turned = e;
        turned.left = e.right;
        turned.right = e.left;
        TcScopedVerdict expected = e.impossible ? TC_SCOPED_REFUSED : TC_SCOPED_ADMITTED;
        assert(!known[i].decided || (check_solve(terms, &e) == expected && check_solve(terms, &turned) == expected));
        check_equation(terms, e);
        for (int request = 0; request < 4; ++request) check_cuts(terms, &e, (TcScopedRequest)request);
        for (int second = 0; second < SECONDS; ++second) check_firing(terms, &e, (Second)second);
        tc_terms_free(terms);
    }
}

static void check_random_equations(uint64_t seed, int count) {
    TcTerms *terms = tc_terms_new();
    open_atoms(terms);
    random_state = seed;
    while (count) {
        Equation e;
        trees = 0;
        if (!random_equation(&e)) continue;
        const Tree *any[OLD_UNKNOWNS];
        free_values(terms, any, e.unknowns);
        if (!normal_instance(e.left, any) || !normal_instance(e.right, any)) continue;
        --count;
        uint64_t next = random_state;
        check_equation(terms, e);
        random_state = next;
    }
    tc_terms_free(terms);
}

/* A term with 2^64 leaves in 64 shared parts, written below `under` binders. */
static TcTerm shared(TcTerms *terms, TcTerm leaf, uint32_t under) {
    for (int level = 0; level < 64; ++level) leaf = pair_of(terms, "p", leaf, leaf);
    while (under--) leaf = tc_binding_form(terms, TC_BINDER_LAMBDA, &leaf, 1);
    return leaf;
}

/* A request on shared terms ends within an ordinary budget, however large they
 * are written out, and its answer is no wrong one. */
static void check_shared_terms(void) {
    TcTerms *terms = tc_terms_new();
    TcTerm f = atom(terms, "f"), x = tc_unknown(terms, 0), y = tc_unknown(terms, 1);
    TcTerm zero = tc_integer(terms, 0), one = tc_integer(terms, 1);
    TcTerm own = tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1), outer = tc_binding_form(terms, TC_BINDER_INDEX, &one, 1);
    TcTerm text = tc_binding_form(terms, TC_BINDER_TEXT, &x, 1), same = tc_binding_form(terms, TC_BINDER_LAMBDA, &own, 1);
    TcTerm under = pair_of(terms, "f", outer, 0), box = tc_binding_form(terms, TC_BINDER_LAMBDA, &under, 1);
    TcTerm redex = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){same, own}, 2);
    TcTerm use = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){x, own}, 2);
    TcTerm near = tc_binding_form(terms, TC_BINDER_LAMBDA, &use, 1);
    TcTerm far = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){x, outer}, 2);
    TcTerm two = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){y, own, f}, 3);
    box = tc_binding_form(terms, TC_BINDER_LAMBDA, &box, 1);   /* moves its argument below a binder */
    far = tc_binding_form(terms, TC_BINDER_LAMBDA, &far, 1);
    far = tc_binding_form(terms, TC_BINDER_LAMBDA, &far, 1);
    TcTerm moved = pair_of(terms, "f", shared(terms, f, 1), 0);
    moved = tc_binding_form(terms, TC_BINDER_LAMBDA, &moved, 1);
    const struct { TcTerm left, right; bool solvable, equal, normal; } asked[] = {
        {shared(terms, redex, 1), shared(terms, own, 1), true, true, true},
        {shared(terms, text, 1), shared(terms, own, 1), true, false, false},
        {near, shared(terms, two, 1), true, false, true},
        {near, shared(terms, pair_of(terms, "f", use, 0), 1), false, false, true},
        {far, shared(terms, own, 2), false, false, true},
        {pair_of(terms, "p", x, tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){box, shared(terms, text, 1)}, 2)),
         pair_of(terms, "p", f, moved), true, false, false},
    };
    for (size_t i = 0; i < sizeof(asked) / sizeof(*asked); ++i) {
        TcTerm left = asked[i].left, right = asked[i].right, values[2] = {0};
        uint32_t total;
        TcScopedVerdict solved = ask(terms, TC_SCOPED_SOLVE, left, right, 2, 1000 * FUEL, values, &total);
        TcScopedVerdict equal = ask(terms, TC_SCOPED_EQUAL, left, right, 2, 1000 * FUEL, NULL, &total);
        TcScopedVerdict different = ask(terms, TC_SCOPED_DIFFERENT, left, right, 2, 1000 * FUEL, NULL, &total);
        TcScopedVerdict normal = ask(terms, TC_SCOPED_NORMALIZE, left, 0, 2, 1000 * FUEL, values, &total);
        assert(solved != (asked[i].solvable ? TC_SCOPED_REFUSED : TC_SCOPED_ADMITTED));
        assert(equal != (asked[i].equal ? TC_SCOPED_REFUSED : TC_SCOPED_ADMITTED));
        assert(different != (asked[i].solvable ? TC_SCOPED_ADMITTED : TC_SCOPED_REFUSED));
        assert(normal == (asked[i].normal ? TC_SCOPED_ADMITTED : TC_SCOPED_REFUSED));
        if (asked[i].equal) assert(values[0] == right);
    }
    /* A bound head has nothing to reduce, even in a shared continuation.
     * The generality check must certify the binding, not give up on it. */
    TcTerm call = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){own, f}, 2);
    TcTerm tree = shared(terms, tc_binding_form(terms, TC_BINDER_LAMBDA, &call, 1), 0);
    TcTerm value;
    uint32_t count;
    assert(ask(terms, TC_SCOPED_SOLVE, x, tree, 1, FUEL, &value, &count) == TC_SCOPED_ADMITTED);
    assert(count == 1 && value == tree);
    tc_terms_free(terms);
}

/* More binders than fit in 16 bits. (x. (y1. ... (h y0)) (g A)) with y0 the
 * variable the function takes is (x. (y1. ... (h (g A)))) for an unknown A
 * from outside, and not for a text A, which would mention x on one side and
 * the last y on the other. */
static void check_many_binders(void) {
    enum { MANY = 65540 };
    TcTerms *terms = tc_terms_new();
    TcTerm unknown = tc_unknown(terms, 0), many = tc_integer(terms, MANY);
    TcTerm taken = tc_binding_form(terms, TC_BINDER_INDEX, &many, 1);
    for (int text = 0; text < 2; ++text) {
        TcTerm part = text ? tc_binding_form(terms, TC_BINDER_TEXT, &unknown, 1) : unknown;
        TcTerm argument = pair_of(terms, "g", part, 0);
        TcTerm function = pair_of(terms, "h", taken, 0), result = pair_of(terms, "h", argument, 0);
        for (int i = 0; i < MANY; ++i) {
            function = tc_binding_form(terms, TC_BINDER_LAMBDA, &function, 1);
            result = tc_binding_form(terms, TC_BINDER_LAMBDA, &result, 1);
        }
        function = tc_binding_form(terms, TC_BINDER_LAMBDA, &function, 1);
        TcTerm use = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){function, argument}, 2);
        TcTerm left = tc_binding_form(terms, TC_BINDER_LAMBDA, &use, 1), right = tc_binding_form(terms, TC_BINDER_LAMBDA, &result, 1);
        uint32_t total;
        assert((ask(terms, TC_SCOPED_EQUAL, left, right, 1, 1000 * FUEL, NULL, &total) == TC_SCOPED_ADMITTED) == !text);
        assert(ask(terms, TC_SCOPED_DIFFERENT, left, right, 1, 1000 * FUEL, NULL, &total) != TC_SCOPED_ADMITTED);
    }
    tc_terms_free(terms);
}

/* ---- The laws of binders --------------------------------------------------
 * The laws that tests/test_abt.c states, for numbered terms. The definitions
 * on trees take the place of the named form. A field under n binders is n
 * lambdas here, and a value put in at place k is read outside the k binders
 * below that place, too, so it is raised by them. */

/* The body of `count` abstractions at their arguments, the outermost first. */
static const Tree *opened(const Tree *t, const Tree *const *argument, uint32_t count, uint32_t inside) {
    if (t->kind == TREE_VARIABLE && t->index >= inside) {
        uint32_t outer = t->index - inside;
        return outer < count ? raised(argument[count - 1 - outer], inside, 0) : variable(t->index - count);
    }
    if (!t->left) return t;
    return tree(t->kind, 0, opened(t->left, argument, count, inside + (t->kind == TREE_LAMBDA)),
                t->right ? opened(t->right, argument, count, inside) : NULL);
}

/* The closed term with a new variable for each of the parts, the last one
 * innermost. The rest of a tuple is no part, nor is a function with only
 * some of its arguments. */
static const Tree *closed_over(const Tree *t, const Tree *const *part, uint32_t count, uint32_t inside,
                               bool whole) {
    for (uint32_t i = 0; whole && i < count; ++i)
        if (same_tree(t, part[i])) return variable(inside + count - 1 - i);
    if (!t->left) return t;
    bool partial = t->kind == TREE_APPLY && t->left->kind == TREE_APPLY;
    return tree(t->kind, 0, closed_over(t->left, part, count, inside + (t->kind == TREE_LAMBDA), !partial),
                t->right ? closed_over(t->right, part, count, inside, t->kind != TREE_FIELD) : NULL);
}

static const Tree *nested(const Tree *t, uint32_t binders) {
    while (binders--) t = lambda(t);
    return t;
}

static bool has_atom(const Tree *t, TcTerm atom) {
    return (t->kind == TREE_ATOM && t->index == atom) || (t->left && has_atom(t->left, atom)) ||
           (t->right && has_atom(t->right, atom));
}

static bool reads_as(const TcTerms *terms, TcTerm term, const Tree *t) {
    return term && same_tree(read_tree(terms, term), t);
}

/* What an operation makes is an operand of later ones, also below more
 * binders. A binder serves many of them: what it remembers has to hold for
 * terms it has not seen, and to end when a collection gives numbers away.
 * Several are open at a time, and a new one can follow one that was closed. */
static void check_binder_laws(void) {
    enum { ROUNDS = 6000, KEPT = 12, PARTS = 3, WIDE = 36, OPEN = 3 };
    static const uint32_t place[] = {0, 1, 2, 31, 32, 33};
    TcTerms *terms = tc_terms_new();
    TcBinder *binders[OPEN];
    assert(terms);
    for (uint32_t i = 0; i < OPEN; ++i) binders[i] = tc_binder_new(terms);
    open_atoms(terms);
    size_t pinned = tc_terms_extent(terms);
    TcTerm kept[KEPT];
    for (uint32_t i = 0; i < KEPT; ++i) kept[i] = random_atoms[i % 9];
    random_state = 1;
    for (uint32_t round = 0; round < ROUNDS; ++round) {
        const Equation open = {.outside = PARTS}, whole = {0};
        const Tree *argument[PARTS], *all[WIDE], *expected, *t;
        TcTerm value[PARTS], many[WIDE], results[4];
        for (uint32_t i = 0; i < OPEN; ++i)
            if (draw(2)) { tc_binder_free(binders[i]); binders[i] = NULL; }
        for (uint32_t i = 0; i < OPEN; ++i)
            if (!binders[i]) binders[i] = tc_binder_new(terms);
        TcBinder *binder = binders[draw(OPEN)];
        assert(binder && binders[0] != binders[1] && binders[1] != binders[2] && binders[2] != binders[0]);
        trees = 0;
        for (uint32_t i = 0; i < PARTS; ++i) {
            /* A summary of the loose variables modulo 32 confuses 0 and 32. */
            argument[i] = draw(2) ? read_tree(terms, kept[draw(KEPT)])
                                  : raised(random_term(&open, 0, 4), draw(3) ? 0 : 31, 1);
            value[i] = write_tree(terms, argument[i], false);
        }
        t = nested(argument[0], draw(6));
        if (!draw(4)) t = field(t, field(argument[1], leaf(TREE_END, 0)));
        TcTerm term = write_tree(terms, t, false);

        const Tree *other = draw(2) ? change(&open, t, 0) : raised(t, 1, 1);
        assert((write_tree(terms, other, false) == term) == same_tree(other, t));
        assert((tc_locally_closed(terms, term) == TC_DECIDED_ADMITTED) ==
               !(mentions_outside(t, 0) || has_atom(t, random_atoms[7]) || has_atom(t, random_atoms[8])));

        /* Whichever operation comes first has to notice a collection. */
        if (draw(2)) assert(reads_as(terms, tc_binder_substitute_at(binder, term, 1, value[0]),
                                     substitute(t, argument[0], 1)));
        /* Shifting twice is shifting by the sum, also after the second one
         * was asked for below binders, where it does not meet the first. */
        for (uint32_t i = 0; i < 3; ++i) {
            uint32_t amount = 1 + draw(3), more = draw(2) ? 30 : 1 + draw(3);
            const Tree *shifted = raised(t, amount, 0), *below = nested(shifted, draw(6));
            results[0] = tc_binder_shift(binder, term, amount);
            assert(reads_as(terms, results[0], shifted));
            assert(reads_as(terms, tc_binder_shift(binder, write_tree(terms, below, false), more),
                            raised(below, more, 0)));
            expected = raised(t, amount + more, 0);
            assert(reads_as(terms, tc_binder_shift(binder, results[0], more), expected));
            assert(reads_as(terms, tc_binder_shift(binder, term, amount + more), expected));
        }
        for (uint32_t i = 0; i < sizeof(place) / sizeof(*place); ++i)
            for (uint32_t j = 0; j < PARTS; ++j) {
                TcTerm result = tc_binder_substitute_at(binder, term, place[i], value[j]);
                assert(reads_as(terms, result, substitute(t, argument[j], place[i])));
                if (!i) results[1] = result;
            }
        for (uint32_t count = 0; count <= PARTS; ++count) {
            results[2] = tc_binder_instantiate(binder, term, value, count);
            assert(reads_as(terms, results[2], opened(t, argument, count, 0)));
        }
        /* Substitutions commute. Value 1 is outside the binder of value 0. */
        assert(tc_binder_substitute(binder, tc_binder_substitute(binder, term, value[0]), value[1]) ==
               tc_binder_substitute(binder, tc_binder_substitute_at(binder, term, 1, value[1]),
                                    tc_binder_substitute(binder, value[0], value[1])));

        /* Many arguments, and one image for each index. A term that uses an
         * index without an image has no result. */
        TcBinderImage image[WIDE];
        uint32_t missing = draw(2) ? draw(3) : WIDE, distinct = 1 + draw(PARTS);
        for (uint32_t i = 0; i < WIDE; ++i) {
            all[i] = argument[i % distinct];
            many[i] = value[i % distinct];
            image[WIDE - 1 - i] = (TcBinderImage){WIDE - 1 - i, many[i]};
        }
        if (missing < WIDE) image[missing].index = UINT32_MAX;
        for (uint32_t i = 0; i < PARTS; ++i)
            assert(reads_as(terms, tc_binder_instantiate(binder, value[i], many, WIDE),
                            opened(argument[i], all, WIDE, 0)));
        expected = opened(t, all, WIDE, 0);
        assert(reads_as(terms, tc_binder_instantiate(binder, term, many, WIDE), expected));
        TcTerm result = 0;
        bool defined = !mentions_outside(t, WIDE) && !uses(t, missing);
        assert(tc_binder_substitute_scope(binder, term, image, WIDE, &result) ==
               (defined ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED));
        assert(!defined || reads_as(terms, result, expected));

        /* Closing refuses an open term. Opening by the names undoes it. */
        const TcTerm name[] = {random_atoms[draw(2)], random_atoms[7 + draw(2)]};
        const Tree *spelled[] = {leaf(TREE_ATOM, name[0]), leaf(TREE_ATOM, name[1])};
        if (draw(4)) t = random_term(&whole, 0, 5);
        term = write_tree(terms, t, false);
        results[3] = tc_binder_capture(terms, name, 2, term);
        if (mentions_outside(t, 0)) {
            assert(!results[3]);
        } else {
            assert(reads_as(terms, results[3], lambda(lambda(closed_over(t, spelled, 2, 0, true)))));
            TcTerm body = tc_item(terms, tc_item(terms, results[3], 1), 1);
            assert(tc_binder_instantiate(binder, body, name, 2) == term);
        }
        /* So does closing over names that did not occur, after opening. */
        TcTerm five = tc_integer(terms, 5), six = tc_integer(terms, 6);
        const TcTerm fresh[] = {tc_binding_form(terms, TC_BINDER_NAME, &five, 1),
                                tc_binding_form(terms, TC_BINDER_NAME, &six, 1)};
        const Tree *inner = random_term(&(Equation){.outside = 2}, 0, 4);
        result = tc_binder_instantiate(binder, write_tree(terms, inner, false), fresh, 2);
        assert(tc_binder_capture(terms, fresh, 2, result) == write_tree(terms, lambda(lambda(inner)), false));
        /* A closed argument, also a compound one, is closed over like a name. */
        const Tree *part = random_term(&whole, 0, 1);
        result = tc_binder_abstract(terms, write_tree(terms, part, false), term);
        assert(mentions_outside(t, 0) ? !result
                                      : reads_as(terms, result, lambda(closed_over(t, &part, 1, 0, true))));

        size_t mark = trees;
        result = results[draw(4)];
        if (result && (read_tree(terms, result), trees - mark <= 200)) kept[draw(KEPT)] = result;
        if (!draw(24)) assert(tc_terms_collect(terms, pinned, kept, KEPT));
    }
    for (uint32_t i = 0; i < OPEN; ++i) tc_binder_free(binders[i]);
    tc_terms_free(terms);
}

/* F = (x. x) solves both premises. A direct capture on the first
 * port can instead produce (x. (y. (@apply x y))). That value fails
 * at the second arity. It cannot certify exhaustion of the search. */
static void check_shorter_capture(void) {
    const char *source =
        "(native-binder lam) "
        "(transform law (take (first (lam (lam (@apply $f ^1 ^0)))) "
        "                     (second (lam (lam (@apply ^1 (@apply $f ^0)))))) "
        "               (make (witness $f))) "
        "(first (lam (lam (@apply ^1 ^0)))) (second (lam (lam (@apply ^1 ^0))))";
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, source, strlen(source), &declarations, &error);
    assert(program);
    size_t count = 0;
    const TcTerm *atoms = tc_program_atoms(program, &count);
    assert(count == 2);
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = FUEL};
    TcOutcomes *moves = tc_successors(program, &step, atoms, count);
    assert(moves && tc_outcomes_complete_memory(moves));
    assert(!tc_outcomes_finished(moves) || tc_outcomes_count(moves));
    tc_outcomes_free(moves);
    tc_program_free(program);
    tc_terms_free(terms);
}

/* A continuation has a Transform frame, not an object-language
 * domain. A typed constructor in its arguments still requires every
 * operand to be well formed even when the body discards that value. */
static void check_code_envelopes(void) {
    TcTerms *terms = tc_terms_new();
    TcProgram *program = read_theory(terms,
        "(native-binder lam) (object-signature) "
        "(result-sort \"Z\" \"Index\") (result-sort \"Nil\" \"Args\") "
        "(result-sort \"ObjectOf\" \"Object\") (congruence \"ObjectOf\" 0 \"Index\") "
        "(congruence \"ObjectOf\" 1 \"Args\") "
        "(transform turn (take (exchange (scope. (@apply $x scope)) $resume)) "
        "                (make (* (@apply $resume (scope. (@apply $x scope))))))");
    TcTerm call = read_term(terms,
        "(exchange (e. (\"ObjectOf\" (\"Z\") (\"Nil\"))) (r. (@ (answer (@apply r unit)))))");
    TcTerm expected = read_term(terms, "(answer (\"ObjectOf\" (\"Z\") (\"Nil\")))");
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = FUEL};
    TcOutcomes *moves = tc_successors(program, &step, &call, 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 1);
    size_t n;
    const TcTerm *answer = tc_outcome_atoms(moves, 0, &n);
    assert(n == 1 && answer[0] == expected);
    tc_outcomes_free(moves);
    ProgramView view = tc_program_view(program);
    const char *tests[] = {
        "(@apply (x. (@ (ok))) (\"ObjectOf\" (\"Z\") (\"Nil\")))",
        "(@apply (x. (@ (ok))) (\"ObjectOf\" (\"Nil\") (\"Z\")))",
        "(@apply (x. (\"Z\")) (\"ObjectOf\" (\"Nil\") (\"Z\")))"
    };
    for (unsigned i = 0; i < 3; ++i) {
        uint64_t remaining = FUEL;
        TcTerm term = read_term(terms, tests[i]);
        TcDecision status = tc_check_applications(terms, &view, &step, term, &remaining);
        assert(status == (i ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED));
    }
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_scoped_laws(void) {
    check_code_envelopes();
    check_shorter_capture();
    check_known_equations();
    check_shared_terms();
    check_many_binders();
    for (uint64_t seed = 1; seed <= 40; ++seed) check_random_equations(seed, 100);
}

int main(void) {
    check_goal_vectors();
    check_functional_calls();
    check_functional_snapshots();
    check_recycled_terms();
    check_repeated_questions();
    check_outer_constructors();
    check_addresses();
    check_marks_of_walks();
    check_written_terms();
    check_local_closure();
    check_binder_laws();
    check_scoped_verdicts();
    check_scoped_laws();
    check_residuals();
    check_kept_state();
    check_name_levels();
    check_names_in_values();
    check_read_ordinals();
    check_suggested_values();
    check_judgment_slice_with_lemma();
    check_judgment_formation();
    check_dependent_generation();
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
    check_refused(
        "(collection Par bag (rest (HashSet Proc)) (sort Proc))\n"
        "(equation Agree (at Proc (A) = (B)))\n",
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
