#include "tcalc_context.h"
#include "tcalc_derivation.h"
#include "tcalc_functional.h"
#include "tcalc_collection.h"
#include "tcalc_syntax.h"
#include "tcalc_pool.h"
#include "tcalc_scoped.h"
#include "tcalc_ref.h"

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

static void check_projection_lifetime(void) {
    TcTerms *terms = tc_terms_new();
    tr_ctx *context = tr_ctx_new(), *other = tr_ctx_new();
    TcScopedProjection projection = {0};
    TcTerm first = tc_symbol(terms, "First", 5);
    assert(tc_scoped_project(terms, context, first, &projection) == tr_const(context, "First"));
    assert(tc_scoped_project(terms, other, first, &projection) == TR_NONE);
    for (int i = 0; i < 128; ++i) {
        TcTerm value = tc_integer(terms, i);
        assert(tc_scoped_project(terms, context, value, &projection) == tr_code(context, i));
    }
    assert(tc_terms_collect(terms, 1, NULL, 0));
    TcTerm second = tc_symbol(terms, "Second", 6);
    assert(second == first);
    assert(tc_scoped_project(terms, context, second, &projection) == tr_const(context, "Second"));
    free(projection.items);
    tr_ctx_free(other);
    tr_ctx_free(context);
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

static TcTerm atom(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

/* One typed input has exactly the same observations through both front
 * ends, including failure, work charged at each advance and evidence. */
static void compare_readers(TcJudgments *declarations, TcProgram *program, TcJudgmentStore *host,
                            size_t index, const TcJudgmentGoal *goal) {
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
        "(infer hit --- (has Zero (Tag Zero)))\n"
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
    compare_readers(d.judgments, program, &host, 0, &goal);
    tag[1] = one;
    args[1] = tc_expression(terms, tag, 2);
    compare_readers(d.judgments, program, &host, 1, &goal);

    TcTerm i = tc_integer(terms, 0), j = tc_integer(terms, 1);
    TcTerm x = tc_binding_form(terms, TC_BINDER_INDEX, &i, 1);
    TcTerm y = tc_binding_form(terms, TC_BINDER_INDEX, &j, 1);
    TcTerm xx = tc_binding_form(terms, TC_BINDER_LAMBDA, &x, 1);
    TcTerm xy = tc_binding_form(terms, TC_BINDER_LAMBDA, &y, 1);
    goal.name = "id";
    args[0] = args[1] = xx;
    compare_readers(d.judgments, program, &host, 2, &goal);
    args[0] = tc_binding_form(terms, TC_BINDER_LAMBDA, &xy, 1);
    args[1] = tc_binding_form(terms, TC_BINDER_LAMBDA, &xx, 1);
    compare_readers(d.judgments, program, &host, 3, &goal);
    args[0] = args[1] = one;
    goal.shared = false;
    goal.suggested = (TcTerm[]){one,zero};
    goal.suggestions = 2;
    compare_readers(d.judgments, program, &host, 4, &goal);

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
        "(rewrite base (at T (root) ~> (A))) (successors T (root))"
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
        if (i == 1) {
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
            do { expected = tc_proof_cursor_next(cursor, &remaining); } while (!expected.value && expected.more);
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

int main(void) {
    check_goal_vectors();
    check_functional_calls();
    check_functional_snapshots();
    check_projection_lifetime();
    check_local_closure();
    check_scoped_verdicts();
    check_residuals();
    check_name_levels();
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
