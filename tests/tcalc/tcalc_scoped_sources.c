/* A direct judgment consuming two typed Space relations. Each relation owns
 * its ordered entry snapshot. Blocked is a separate, possibly empty read. */
#define _POSIX_C_SOURCE 200809L
#include "tcalc_syntax.h"
#include "tcalc_space.h"
#include "tcalc_binder.h"
#include "space.h"
#include "space_theory.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Space *space;
    SpaceHeadClockStamp stamp;
    SpaceHeadSnapshot snapshot;
    SymbolId head;
    const char *name;
    size_t width;
} Source;

typedef struct {
    Source sources[3];
    TcTerm *entries;
    size_t count, capacity, imports, writes;
    TcTerm published;
    Atom *insert_at_commit;
} ScopedSources;

static uint64_t revision(void *store) {
    ScopedSources *registry = store;
    for (size_t i = 0; i < 3; ++i) {
        Source *s = &registry->sources[i];
        if (!space_theory_head_clock_current(s->space, &s->stamp)) return 2;
    }
    return 1;
}

/* The copied entries and their term pool outlive both cursors. This
 * host offers read-only access to that immutable sequence. */
static uint64_t captured_revision(void *store) { (void)store; return 1; }

static size_t extent(void *store) { return ((ScopedSources *)store)->count; }

static TcStoreStatus retrieve(void *store, TcDecideScope *scope, TcTerms *terms,
                              TcOccurrence place, TcTerm *out) {
    (void)scope;
    (void)terms;
    ScopedSources *registry = store;
    assert(place < registry->count);
    ++registry->imports;
    *out = registry->entries[place];
    return TC_STORE_READY;
}

static TcCommitStatus publish(void *store, const TcTerms *terms, const TcOccurrence *taken,
                              size_t ntaken, const TcTerm *made, size_t nmade) {
    (void)terms;
    (void)taken;
    ScopedSources *registry = store;
    if (registry->insert_at_commit) {
        space_add(registry->sources[2].space, registry->insert_at_commit);
        registry->insert_at_commit = NULL;
    }
    if (revision(store) != 1 || ntaken || nmade != 1 || registry->published)
        return TC_COMMIT_REFUSED;
    registry->published = made[0];
    ++registry->writes;
    return TC_COMMIT_DONE;
}

static void capture(ScopedSources *registry, Source *source, TcTerms *terms) {
    assert(space_theory_head_clock_capture(source->space, source->head,
        SPACE_THEORY_ROLE_DATA | SPACE_THEORY_ROLE_DECLS | SPACE_THEORY_ROLE_ALIAS, &source->stamp));
    assert(space_head_snapshot_init(source->space, &source->snapshot));
    if (source->width == 3 && !space_head_has_declared_arrow_result(
            source->space, source->head, 1u, atom_symbol_literal_id("Number"))) return;
    SpaceOccurrenceCursor cursor;
    assert(space_head_snapshot_scan(&source->snapshot, source->head, source->width, 0, &cursor));
    SpaceOccurrenceCursorStep status;
    Atom *entry;
    while ((status = space_occurrence_cursor_next(&cursor, NULL, &entry)) == SPACE_OCCURRENCE_CURSOR_ITEM) {
        assert(entry && entry->kind == ATOM_EXPR && entry->expr.len == source->width);
        assert(atom_is_symbol_id(entry->expr.elems[0], source->head));
        TcTerm fields[3] = {tc_symbol(terms, source->name, strlen(source->name))};
        for (size_t j = 1; j < source->width; ++j) {
            Atom *field = entry->expr.elems[j];
            assert(field->kind == ATOM_GROUNDED && field->ground.gkind == GV_INT);
            fields[j] = tc_integer(terms, field->ground.ival);
        }
        if (registry->count == registry->capacity) {
            registry->capacity = registry->capacity ? 2 * registry->capacity : 4;
            registry->entries = realloc(registry->entries, registry->capacity * sizeof(TcTerm));
            assert(registry->entries);
        }
        TcTerm atom = tc_expression(terms, fields, source->width);
        assert(atom);
        registry->entries[registry->count++] = atom;
    }
    assert(status == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&cursor);
}

static void release(ScopedSources *registry) {
    for (size_t i = 0; i < 3; ++i) space_head_snapshot_release(&registry->sources[i].snapshot);
    free(registry->entries);
}

static ScopedSources open_registry(TcTerms *terms, Space *first, Space *second, SymbolId edge, SymbolId blocked) {
    ScopedSources registry = {.sources = {
        {.space = first, .head = edge, .width = 3, .name = "First"},
        {.space = second, .head = edge, .width = 3, .name = "Second"},
        {.space = second, .head = blocked, .width = 2, .name = "Blocked"},
    }};
    for (size_t i = 0; i < 3; ++i) capture(&registry, &registry.sources[i], terms);
    assert(revision(&registry) == 1);
    return registry;
}

static TcJudgmentStore host_for(ScopedSources *registry) {
    return (TcJudgmentStore){.ops = {.store = registry, .import = retrieve, .commit = publish},
                             .size = extent, .revision = revision};
}

static const char expected[] = "(answer handoff (arguments (a. (Box a)) 11 19) (evidence 5))\n";

static char *run_batch(TcDeclarations declarations, TcProgram *program, TcInterpretation how,
                       ScopedSources *registry) {
    TcJudgmentStore host = host_for(registry);
    char *text = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&text, &length);
    assert(out && tc_judgments_run_on(declarations.judgments, program, &how, &host, out, stderr) == 0);
    assert(fclose(out) == 0);
    return text;
}

static void expect_readback(TcJudgmentRead *read, const char *text, size_t width) {
    char *answer = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&answer, &length);
    assert(out && tc_judgment_read_print(read, out));
    assert(!tc_judgment_read_print(read, out) && fclose(out) == 0);
    assert(length == width && memcmp(text, answer, width) == 0);
    free(answer);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *in = fopen(argv[1], "r");
    char text[8192];
    assert(in);
    size_t size = fread(text, 1, sizeof(text), in);
    assert(feof(in) && !ferror(in) && fclose(in) == 0);
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, size, &declarations, &error);
    assert(program && declarations.judgments);
    TcInterpretation how = {.budget = 100000};

    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena;
    arena_init(&arena);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space first, second;
    space_init_with_universe(&first, &universe);
    space_init_with_universe(&second, &universe);
    Atom *edge = atom_symbol(&arena, "edge");
    Atom *blocked = atom_symbol(&arena, "blocked");
    SymbolId edge_id = atom_symbol_register_id(edge);
    SymbolId blocked_id = atom_symbol_register_id(blocked);
    Atom *number = atom_symbol(&arena, "Number");
    Atom *type = atom_expr3(&arena, atom_symbol(&arena, ":"), edge,
        atom_expr3(&arena, atom_symbol(&arena, "->"), number, number));
    Atom *first_fact = atom_expr3(&arena, edge, atom_int(&arena, 7), atom_int(&arena, 11));
    Atom *second_fact = atom_expr3(&arena, edge, atom_int(&arena, 11), atom_int(&arena, 19));
    Atom *block = atom_expr2(&arena, blocked, atom_int(&arena, 1));
    space_add(&first, first_fact);
    space_add(&second, second_fact);
    space_add(&first, type);
    space_add(&second, type);
    ScopedSources base = open_registry(terms, &first, &second, edge_id, blocked_id);
    TcInterpretation short_run = how;
    short_run.budget = 1;
    char *partial = run_batch(declarations, program, short_run, &base);
    assert(!base.writes && !base.published && !strstr(partial, "(published "));
    free(partial);
    char *whole = run_batch(declarations, program, how, &base);
    assert(strncmp(whole, expected, strlen(expected)) == 0);
    assert(strstr(whole, "(published (published 1 (Result (a. (Box a)) 11 19)))\n"));
    assert(base.writes == 1 && base.published);
    char *end = strstr(whole, "(queried handoff answered)\n");
    assert(end);
    size_t width = (size_t)(end - whole) + strlen("(queried handoff answered)\n");
    release(&base);
    /* The same removal preserves a retained snapshot and invalidates a
     * live premise. Both start with exactly the same occurrence handles. */
    {
        ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
        TcJudgmentStore live = host_for(&r), frozen = live;
        frozen.revision = captured_revision;
        frozen.ops.commit = NULL;
        frozen.stable_imports = true;
        TcJudgmentRead *a = tc_judgment_read_open(declarations.judgments, program, &how, &live, 0);
        TcJudgmentRead *b = tc_judgment_read_open(declarations.judgments, program, &how, &frozen, 0);
        assert(a && b);
        assert(tc_judgment_read_advance(a, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
        assert(tc_judgment_read_advance(b, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
        assert(space_remove(&second, second_fact));
        size_t used = 1;
        assert(tc_judgment_read_advance(a, SIZE_MAX, &used) == TC_JUDGMENT_READ_INVALIDATED && !used);
        assert(tc_judgment_read_advance(b, SIZE_MAX, &used) == TC_JUDGMENT_READ_FINISHED && used);
        expect_readback(b, whole, width);
        assert(!r.writes);
        tc_judgment_read_close(a);
        tc_judgment_read_close(b);
        release(&r);
        space_add(&second, second_fact);
    }
    /* A previously empty relation changes as the host acquires the
     * write. A completed answer cannot authorize this publication. */
    {
        ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
        r.insert_at_commit = block;
        char *late = run_batch(declarations, program, how, &r);
        assert(!r.insert_at_commit && !r.writes && !r.published);
        assert(strstr(late, expected) && strstr(late, "(fired publish refused)"));
        assert(!strstr(late, "(published "));
        free(late);
        release(&r);
        assert(space_remove(&second, block));
    }
    /* Cancel an owned read inside a premise, then try restoring a stale
     * continuation. Neither action can run a pending negative query. */
    for (unsigned invalidate = 0; invalidate <= 1; ++invalidate) {
        ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
        TcJudgmentStore host = host_for(&r);
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
        assert(read);
        while (!r.imports) assert(tc_judgment_read_advance(read, 1, NULL) == TC_JUDGMENT_READ_PAUSED);
        size_t before = r.imports;
        CettaOwnedContinuation parked = {0};
        CettaContinuationMachine machine = cetta_tcalc_judgment_machine(&read);
        assert(cetta_continuation_capture(machine, &parked) == CETTA_CONTINUATION_READY && !read);
        if (invalidate) {
            space_add(&second, block);
            assert(cetta_continuation_restore(machine, &parked) == CETTA_CONTINUATION_INVALIDATED);
            assert(parked.payload && !read);
            assert(space_remove(&second, block));
        }
        cetta_owned_continuation_destroy(&parked);
        assert(before == r.imports && !r.writes);
        release(&r);
    }
    size_t total = 0, last = 0;
    /* Repeated small allowances and one large allowance must read the
     * same proof, in addition to the single-cut comparisons below. */
    const size_t quanta[] = {1, 2, 7};
    for (size_t i = 0; i < sizeof(quanta) / sizeof(*quanta); ++i) {
        ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
        TcJudgmentStore host = host_for(&r);
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
        assert(read);
        size_t used, work = 0;
        TcJudgmentReadStatus state;
        do {
            state = tc_judgment_read_advance(read, quanta[i], &used);
            work += used;
            assert(work <= how.budget && !r.writes);
        } while (state == TC_JUDGMENT_READ_PAUSED);
        assert(state == TC_JUDGMENT_READ_FINISHED && work);
        if (!i) total = work;
        assert(work == total);
        TcJudgmentResult result;
        TcJudgmentAnswer reply;
        size_t before = r.imports;
        assert(tc_judgment_read_result(read, &result) && result.verdict == TC_JUDGMENT_ANSWERED);
        assert(result.answers == 1 && result.evidence >= 5);
        assert(tc_judgment_read_answer(read, 0, &reply) && reply.evidence == 5);
        assert(tc_length(terms, reply.arguments) == 4 &&
               tc_binder_tag(terms, tc_item(terms, reply.arguments, 1)) == TC_BINDER_LAMBDA &&
               tc_value(terms, tc_item(terms, reply.arguments, 2)) == 11 &&
               tc_value(terms, tc_item(terms, reply.arguments, 3)) == 19);
        TcJudgmentEvidence proof;
        assert(tc_judgment_read_evidence(read, reply.evidence, &proof));
        assert(proof.absence_count == 1 && proof.parent_count == 2);
        assert(!tc_judgment_read_evidence(read, 0, &proof));
        assert(!tc_judgment_read_answer(read, result.answers, &reply) && before == r.imports);
        expect_readback(read, whole, width);
        tc_judgment_read_close(read);
        release(&r);
    }
    /* Split at every reachable frontier, including after the last answer.
     * Each new run receives fresh entry pins. */
    for (size_t cut = 0; ; ++cut) {
        ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
        TcJudgmentStore host = host_for(&r);
        TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
        assert(read);
        size_t used = 0, rest = 0;
        TcJudgmentReadStatus state = tc_judgment_read_advance(read, cut, &used);
        assert(state != TC_JUDGMENT_READ_INVALIDATED);
        if (!cut) assert(!used && !r.imports);
        if (state == TC_JUDGMENT_READ_PAUSED) {
            Atom *unrelated = atom_expr2(&arena, atom_symbol(&arena, "note"), atom_int(&arena, cut));
            CettaOwnedContinuation parked = {0};
            CettaContinuationMachine machine = cetta_tcalc_judgment_machine(&read);
            assert(cetta_continuation_capture(machine, &parked) == CETTA_CONTINUATION_READY && !read);
            TcJudgmentRead *other = NULL;
            assert(cetta_continuation_restore(cetta_tcalc_judgment_machine(&other), &parked)
                   == CETTA_CONTINUATION_UNSUPPORTED && !other && parked.payload);
            space_add(&first, unrelated);
            assert(cetta_continuation_restore(machine, &parked) == CETTA_CONTINUATION_READY);
            assert(!parked.payload && read);
            assert(tc_judgment_read_advance(read, SIZE_MAX, &rest) == TC_JUDGMENT_READ_FINISHED);
        }
        assert(total && used + rest == total && !r.writes);
        expect_readback(read, whole, width);
        tc_judgment_read_close(read);
        release(&r);
        if (state == TC_JUDGMENT_READ_FINISHED) { last = cut; break; }
        assert(cut < 1024);
    }
    Space *owners[] = {&first, &second, &first, &second, &second};
    Atom *changes[] = {first_fact, second_fact, type, type, block};
    for (size_t i = 0; i < 5; ++i) {
        /* A dependency can change before the first read, in the middle
         * of a failed premise, or after completion but before readback. */
        for (size_t cut = 0; cut <= last; ++cut) {
            ScopedSources r = open_registry(terms, &first, &second, edge_id, blocked_id);
            TcJudgmentStore host = host_for(&r);
            TcJudgmentRead *read = tc_judgment_read_open(declarations.judgments, program, &how, &host, 0);
            assert(read);
            TcJudgmentReadStatus state = tc_judgment_read_advance(read, cut, NULL);
            assert(state == (cut < last ? TC_JUDGMENT_READ_PAUSED : TC_JUDGMENT_READ_FINISHED));
            size_t before = r.imports, used = 1;
            if (i < 4) assert(space_remove(owners[i], changes[i]));
            if (i < 2 || i == 4) space_add(owners[i], changes[i]);
            if (cut < last) {
                assert(tc_judgment_read_advance(read, 7, &used) == TC_JUDGMENT_READ_INVALIDATED);
                assert(!used);
            }
            TcJudgmentResult result;
            assert(!tc_judgment_read_result(read, &result));
            const char stale[] = "(queried handoff stale)\n";
            expect_readback(read, stale, sizeof(stale) - 1);
            assert(before == r.imports && !r.writes);
            tc_judgment_read_close(read);
            release(&r);
            if (cut < last) {
                if (i == 2 || i == 3) space_add(owners[i], type);
                if (i == 4) assert(space_remove(&second, block));
            }
        }
        ScopedSources fresh = open_registry(terms, &first, &second, edge_id, blocked_id);
        char *rerun = run_batch(declarations, program, how, &fresh);
        assert(fresh.writes == (i < 2 ? 1u : 0u));
        assert(strstr(rerun, i < 2 ? "(fired publish published)" : "(fired publish refused)"));
        free(rerun);
        release(&fresh);
        if (i == 2 || i == 3) space_add(owners[i], type);
        if (i == 4) assert(space_remove(&second, block));
    }
    printf("PASS: direct scoped judgment, %zu frontier cuts, %zu work, two sources and five edits\n", last + 1, total);
    free(whole);
    space_free(&second);
    space_free(&first);
    term_universe_free(&universe);
    arena_free(&arena);
    symbol_table_free(&symbols);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
    return 0;
}
