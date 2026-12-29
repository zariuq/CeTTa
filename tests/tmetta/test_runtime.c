#define _POSIX_C_SOURCE 200809L
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "tmetta_internal.h"
#include "relay_type.h"
#include "abt_places.h"
#include "runtime_session.h"
#include "runtime_names.h"
#include "parser.h"
#include "space_match_reader.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { CettaRuntimeSession runtime; Arena source, output, retained; } Fixture;

static bool refuse_answers, answers_refused;
static unsigned matches_until_refusal;
static unsigned successful_scan_binds;
static unsigned consumed_bindings;
static unsigned consumed_joins;
static unsigned joined_bindings;
static Arena *capture_copy_arena;
static AtomDeepCopySession *capture_copy_session;
static unsigned capture_copies_until_refusal;
static bool capture_copy_refused;
static unsigned opened_places;
static Atom *observed_body;
static unsigned observed_batches;

Atom *__real_abt_instantiate_places(const AbtSignature *, Arena *, const CettaMamPlace *,
                                    unsigned, Atom *);
Atom *__wrap_abt_instantiate_places(const AbtSignature *signature, Arena *arena,
                                    const CettaMamPlace *slots, unsigned count, Atom *term) {
    if (count) ++opened_places;
    if (term == observed_body && count == 2) ++observed_batches;
    return __real_abt_instantiate_places(signature, arena, slots, count, term);
}

bool __real_match_atoms(Atom *left, Atom *right, Bindings *bindings, Arena *arena);
bool __real_match_atoms_builder(Atom *left, Atom *right, BindingsBuilder *bindings, Arena *arena);
AtomDeepCopySession *__real_atom_deep_copy_session_new(Arena *arena);
Atom *__real_atom_deep_copy_session_copy(AtomDeepCopySession *, Atom *);

AtomDeepCopySession *__wrap_atom_deep_copy_session_new(Arena *arena) {
    AtomDeepCopySession *session = __real_atom_deep_copy_session_new(arena);
    if (arena == capture_copy_arena) capture_copy_session = session;
    return session;
}

Atom *__wrap_atom_deep_copy_session_copy(AtomDeepCopySession *session, Atom *source) {
    if (capture_copy_arena && session == capture_copy_session &&
        capture_copies_until_refusal && !--capture_copies_until_refusal) {
        capture_copy_refused = true;
        return NULL;
    }
    return __real_atom_deep_copy_session_copy(session, source);
}

static bool refuse_match(void) {
    if (!matches_until_refusal || --matches_until_refusal) return false;
    assert(cetta_native_memory_recover());
    return true;
}

bool __wrap_match_atoms(Atom *left, Atom *right, Bindings *bindings, Arena *arena) {
    return !refuse_match() && __real_match_atoms(left, right, bindings, arena);
}

bool __wrap_match_atoms_builder(Atom *left, Atom *right, BindingsBuilder *bindings, Arena *arena) {
    return !refuse_match() && __real_match_atoms_builder(left, right, bindings, arena);
}

bool __real_match_atoms_atom_id_epoch(Atom *, const TermUniverse *, AtomId,
    Bindings *, Arena *, CettaFrameIdentity);
bool __wrap_match_atoms_atom_id_epoch(Atom *left, const TermUniverse *universe, AtomId right,
    Bindings *bindings, Arena *arena, CettaFrameIdentity epoch) {
    return !refuse_match() &&
        __real_match_atoms_atom_id_epoch(left, universe, right, bindings, arena, epoch);
}

SpaceMatchOccurrenceVerdict __real_space_match_scan_bind(const SpaceMatchScan *,
    SpaceMatchScanOccurrence, Atom *, const Bindings *, Arena *, Bindings *, CettaFrameIdentity *);
SpaceMatchOccurrenceVerdict __wrap_space_match_scan_bind(const SpaceMatchScan *scan,
    SpaceMatchScanOccurrence row, Atom *pattern, const Bindings *seed, Arena *arena, Bindings *out,
    CettaFrameIdentity *opening) {
    SpaceMatchOccurrenceVerdict result =
        __real_space_match_scan_bind(scan, row, pattern, seed, arena, out, opening);
    if (result == SPACE_MATCH_OCCURRENCE_MET) ++successful_scan_binds;
    return result;
}

bool __real_space_match_join_bind(const SpaceMatchJoin *, const Bindings *, Bindings *);
bool __wrap_space_match_join_bind(const SpaceMatchJoin *join, const Bindings *seed, Bindings *out) {
    if (refuse_match()) return false;
    bool ok = __real_space_match_join_bind(join, seed, out);
    if (ok) ++joined_bindings;
    return ok;
}

void __real_space_match_stream_take(SpaceMatchStream *, Bindings *);
void __wrap_space_match_stream_take(SpaceMatchStream *stream, Bindings *out) {
    assert(stream->ready);
    ++consumed_bindings;
    if (stream->join) ++consumed_joins;
    __real_space_match_stream_take(stream, out);
}

bool __real_cetta_native_handle_alloc(CettaLibraryContext *, const char *,
    void *, CettaNativeHandleFreeFn, uint64_t *);

bool __wrap_cetta_native_handle_alloc(CettaLibraryContext *context, const char *kind,
    void *value, CettaNativeHandleFreeFn release, uint64_t *id) {
    if (refuse_answers && strcmp(kind, "tmetta-answers") == 0) {
        answers_refused = true;
        return false;
    }
    return __real_cetta_native_handle_alloc(context, kind, value, release, id);
}

static Atom *parse(Fixture *fixture, const char *source) {
    Atom **forms = NULL;
    int count = parse_metta_text(source, &fixture->source, &forms);
    assert(count == 1);
    Atom *result = forms[0];
    free(forms);
    return result;
}

static Atom *ask_atom(Fixture *fixture, Atom *source) {
    EvalOutcome result;
    eval_outcome_init(&result);
    eval_top_with_registry_outcome(&fixture->runtime.space, &fixture->output,
        &fixture->source, &fixture->runtime.registry, source, &result, NULL, NULL);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    Atom *answer = atom_deep_copy(&fixture->retained, result.results.items[0]);
    assert(answer);
    eval_outcome_free(&result);
    arena_free(&fixture->output);
    arena_init_detached(&fixture->output);
    return answer;
}

static Atom *ask(Fixture *fixture, const char *source) { return ask_atom(fixture, parse(fixture, source)); }

static void define(Fixture *fixture, const char *source) {
    Atom *atom = parse(fixture, source);
    assert(space_admit_atom_from_source_arena(&fixture->runtime.space, NULL, &fixture->source, atom));
}

static void number(Atom *value, int64_t expected) {
    assert(value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT && value->ground.ival == expected);
}

static void publication(Fixture *fixture) {
    Space left, right;
    TermUniverse *universe = cetta_library_context_universe(&fixture->runtime.libraries);
    assert(space_try_init_with_universe(&left, universe));
    assert(space_try_init_with_universe(&right, universe));
    Atom *coin = atom_symbol(&fixture->source, "coin");
    Atom *done = atom_symbol(&fixture->source, "done");
    assert(space_admit_atom(&left, NULL, coin) && space_admit_atom(&right, NULL, coin));
    Space *destinations[] = {&left, &right};
    Space *prepared[] = {space_heap_clone_shallow(&left), space_heap_clone_shallow(&right)};
    assert(prepared[0] && prepared[1]);
    SpaceReadToken versions[] = {space_read_token(&left), space_read_token(&right)};
    assert(space_remove(prepared[0], coin) && space_remove(prepared[1], coin));
    assert(space_admit_atom(prepared[0], NULL, done));
    assert(space_admit_atom(&left, NULL, done));
    /* A stale first participant cannot spend a current second participant. */
    assert(!space_publish_native_replacements(destinations, prepared, versions, 2));
    assert(space_contains_exact(&left, coin) && space_contains_exact(&right, coin));
    Space *reversed[] = {&right, &left};
    Space *reversed_next[] = {prepared[1], prepared[0]};
    SpaceReadToken reversed_versions[] = {versions[1], versions[0]};
    assert(!space_publish_native_replacements(reversed, reversed_next, reversed_versions, 2));
    assert(space_read_token_matches_live_space(versions[1], &right));
    assert(space_contains_exact(&right, coin) && space_contains_exact(&left, done));
    /* Retry against a new snapshot, retaining the intervening write to left. */
    space_free(prepared[0]);
    free(prepared[0]);
    versions[0] = space_read_token(&left);
    prepared[0] = space_heap_clone_shallow(&left);
    assert(prepared[0] && space_remove(prepared[0], coin));
    assert(space_publish_native_replacements(destinations, prepared, versions, 2));
    assert(space_length64(&left) == 1 && space_contains_exact(&left, done));
    assert(space_length64(&right) == 0);
    /* Retired copies own the previous contents and can be reclaimed now. */
    for (size_t i = 0; i < 2; ++i) { space_free(prepared[i]); free(prepared[i]); }
    assert(space_contains_exact(&left, done));
    prepared[0] = space_heap_clone_shallow(&left);
    assert(prepared[0]);
    versions[0] = space_read_token(&left);
    Space *aliases[] = {&left, &left};
    Space *next[] = {prepared[0], prepared[0]};
    SpaceReadToken repeated[] = {versions[0], versions[0]};
    assert(!space_publish_native_replacements(aliases, next, repeated, 2));
    assert(space_contains_exact(&left, done));
    space_free(prepared[0]); free(prepared[0]);
    space_free(&left); space_free(&right);
}

/* A delivered row survives retirement of the private copies. If the
 * mailbox changed first, neither participant can publish a stale plan. */
static void ordered_publication(Fixture *fixture) {
    Space inbox, receipt;
    TermUniverse *u = cetta_library_context_universe(&fixture->runtime.libraries);
    assert(space_try_init_with_universe(&inbox, u));
    assert(space_try_init_with_universe(&receipt, u));
    inbox.kind = receipt.kind = SPACE_KIND_QUEUE;
    space_set_strict(&inbox, true);
    space_set_strict(&receipt, true);
    Atom *old = parse(fixture, "(mail 0 ack)");
    Atom *first = parse(fixture, "(mail 1 ping)");
    Atom *second = parse(fixture, "(mail 2 ping)");
    space_add(&inbox, old);
    space_add(&inbox, first);
    space_add(&inbox, second);
    assert(space_pop(&inbox, NULL));
    Space *dest[] = {&inbox, &receipt};
    Space *next[] = {space_heap_clone_shallow(&inbox), space_heap_clone_shallow(&receipt)};
    assert(next[0] && next[1]);
    SpaceReadToken version[] = {space_read_token(&inbox), space_read_token(&receipt)};
    Atom *moved;
    assert(space_pop(next[0], &moved) && atom_eq(moved, first));
    space_add(next[1], moved);
    space_add(&receipt, old);
    assert(!space_publish_native_replacements(dest, next, version, 2));
    assert(space_read_token_matches_live_space(version[0], &inbox));
    assert(space_length64(&inbox) == 2 && atom_eq(space_peek(&inbox), first));
    assert(space_length64(&receipt) == 1 && atom_eq(space_peek(&receipt), old));
    space_free(next[1]);
    free(next[1]);
    next[1] = space_heap_clone_shallow(&receipt);
    assert(next[1]);
    version[1] = space_read_token(&receipt);
    space_add(next[1], first);
    space_set_strict(next[1], false);
    assert(!space_publish_native_replacements(dest, next, version, 2));
    space_set_strict(next[1], true);
    assert(space_publish_native_replacements(dest, next, version, 2));
    for (size_t i = 0; i < 2; ++i) {
        assert(!space_read_token_matches_live_space(version[i], dest[i]));
        space_free(next[i]);
        free(next[i]);
    }
    assert(space_length64(&inbox) == 1 && atom_eq(space_peek(&inbox), second));
    assert(space_length64(&receipt) == 2 && atom_eq(space_peek(&receipt), old));
    assert(space_pop(&receipt, NULL) && atom_eq(space_peek(&receipt), first));
    space_free(&inbox);
    space_free(&receipt);
}

/* A program follows a space that it links, and its own rules stay. */
static void linked_space(Fixture *fixture) {
    Space linked;
    assert(space_try_init_with_universe(&linked,
        cetta_library_context_universe(&fixture->runtime.libraries)));
    Atom *first = parse(fixture, "(= (far) 1)");
    assert(space_admit_atom(&linked, NULL, first));
    assert(space_add_dependency(&fixture->runtime.space, &linked));
    number(ask(fixture, "(far)"), 1);
    define(fixture, "(= (near) (+ 10 (far)))");
    number(ask(fixture, "(near)"), 11);
    assert(space_remove(&linked, first));
    assert(space_admit_atom(&linked, NULL, parse(fixture, "(= (far) 2)")));
    number(ask(fixture, "(near)"), 12);
    space_free(&linked);
    assert(atom_eq(ask(fixture, "(far)"), parse(fixture, "(far)")));
}

/* Compiling a module under its own binders must leave the caller's
 * reading of its imports usable. An edit to those imports, or a new
 * binder in the caller, must still invalidate the affected judgments. */
static void retained_imports(Fixture *fixture) {
    CettaLibraryContext *ctx = &fixture->runtime.libraries;
    Space *own = &fixture->runtime.space, linked, temporary;
    assert(tm_runtime(ctx));
    assert(space_try_init_with_universe(&linked, cetta_library_context_universe(ctx)));
    assert(space_try_init_with_universe(&temporary, cetta_library_context_universe(ctx)));
    Atom *seed = parse(fixture, "(: seed (Definition Nat zero))");
    assert(space_admit_atom(&linked, NULL, seed));
    assert(space_add_dependency(own, &linked));
    define(fixture, "(: bind (AbtSignature LeafBody (Fields code) (Bind1 code)))");
    define(fixture, "(: pick (Definition Nat (Ref seed)))");

    TmProgram *first = tm_program(ctx, own);
    assert(first && !first->error && first->own >= 2 && first->own < first->text_count);
    tm_program_retain(first);
    Arena *work = &fixture->output;
    Atom *query = parse(fixture, "(Ref pick)");
    CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment cold = relay_judge(first, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
    assert(cold.outcome == CETTA_NIK_OUTCOME_ESTABLISHED && tm_named(cold.normal, "zero"));
    assert(first->admission && cold.steps > 1 && cold.steps < INT32_MAX);

    TmProgram *other = tm_program(ctx, &temporary);
    assert(other && !other->error && other->signature != first->signature);
    assert(other->texts[0] != first->texts[0]);
    episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment absent = relay_judge(other, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
    assert(absent.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT);
    define(fixture, "(= (another) 1)");
    TmProgram *later = tm_program(ctx, own);
    assert(later && later != first && !later->error && later->own == first->own);
    for (uint32_t i = 0; i < first->text_count; ++i)
        assert(later->texts[i] == first->texts[i]);
    for (int fuel = 0; fuel <= (int)cold.steps; ++fuel) {
        episode = cetta_eval_episode_begin(NULL, fuel);
        RelayJudgment result = relay_judge(later, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
        assert(result.steps == (uint64_t)fuel && episode.steps_spent == result.steps);
        if (result.steps < cold.steps) {
            assert(episode.completion == CETTA_EVAL_INCOMPLETE_FUEL);
            assert(result.outcome == CETTA_NIK_OUTCOME_INCOMPLETE);
        } else {
            assert(episode.completion == CETTA_EVAL_COMPLETE);
            assert(result.outcome == cold.outcome && atom_eq(cold.normal, result.normal));
            assert(later->admission == first->admission);
        }
    }

    define(fixture, "(: bind2 (AbtSignature NodeBody (Fields code) (Bind1 code)))");
    TmProgram *changed = tm_program(ctx, own);
    assert(changed && !changed->error && changed->signature != first->signature);
    assert(changed->texts[0] != first->texts[0]);
    episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment fresh = relay_judge(changed, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
    assert(fresh.outcome == cold.outcome && atom_eq(fresh.normal, cold.normal));
    assert(changed->admission != first->admission);

    assert(space_remove(&linked, seed));
    assert(space_admit_atom(&linked, NULL, parse(fixture, "(: seed (Definition Bool True))")));
    TmProgram *revised = tm_program(ctx, own);
    assert(revised && !revised->error);
    episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment bad = relay_judge(revised, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
    assert(bad.outcome == CETTA_NIK_OUTCOME_REFUTED && tm_named(bad.declaration, "pick"));
    episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment saved = relay_judge(first, work, &episode, query, NULL, NULL, RELAY_NORMALIZE, NULL);
    assert(saved.outcome == cold.outcome && atom_eq(saved.normal, cold.normal));
    tm_program_release(first);
    space_free(&temporary);
    space_free(&linked);
}

/* Check the same written term in a different arena, then extend the
 * signature. The full question must match, even for an opaque name.
 * Count binder openings to distinguish reuse from a second check. */
typedef enum { COLD, SUBMITTED, WRONG_BODY, WRONG_TYPE, NEW_PREFIX, OPAQUE } Submission;

static uint64_t publish_checked(Fixture *fixture, Submission mode, int fuel) {
    CettaLibraryContext *ctx = &fixture->runtime.libraries;
    Space space;
    assert(space_try_init_with_universe(&space, cetta_library_context_universe(ctx)));
    assert(space_admit_atom(&space, NULL, parse(fixture,
        "(: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))")));
    TmProgram *start = tm_program(ctx, &space);
    assert(start && !start->error);
    Atom *unit = atom_unit(&fixture->source);
    Arena *work = &fixture->output;
    ArenaMark mark = arena_mark(work);
    CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, -1);
    Atom *term = mode == COLD ? unit : parse(fixture, "(Lam (Ref id (idx 0)))");
    Atom *goal = mode == COLD ? NULL : parse(fixture, "(Pi Nat Nat)");
    RelayJudgment first = relay_judge(start, work, &episode, term, goal, NULL, RELAY_SOURCE, NULL);
    assert(first.outcome == CETTA_NIK_OUTCOME_ESTABLISHED);
    arena_reset(work, mark);
    if (mode == SUBMITTED && fuel < 0) {
        assert(first.steps > 0 && first.steps < INT32_MAX);
        for (int i = 0; i <= (int)first.steps; ++i) {
            episode = cetta_eval_episode_begin(NULL, i);
            opened_places = 0;
            RelayJudgment repeat = relay_judge(start, work, &episode, term, goal, NULL, RELAY_SOURCE, NULL);
            assert(repeat.steps == (uint64_t)i && repeat.steps == episode.steps_spent);
            if (i < (int)first.steps) {
                assert(episode.completion == CETTA_EVAL_INCOMPLETE_FUEL);
                assert(repeat.outcome == CETTA_NIK_OUTCOME_INCOMPLETE);
            } else {
                assert(episode.completion == CETTA_EVAL_COMPLETE && !opened_places);
                assert(repeat.outcome == first.outcome && atom_eq(repeat.type, goal));
            }
            arena_reset(work, mark);
        }
    }
    if (mode == NEW_PREFIX)
        assert(space_admit_atom(&space, NULL, parse(fixture, "(: between (Definition Nat zero))")));
    const char *row = mode == WRONG_BODY ?
        "(: f (Definition (Pi n Nat Nat) (fn n (Ref id True))))" : mode == WRONG_TYPE ?
        "(: f (Definition (Pi n Nat Bool) (fn n (Ref id n))))" : mode == OPAQUE ?
        "(: f (Opaque (Pi n Nat Nat) (fn n (Ref id n))))" :
        "(: f (Definition (Pi n Nat Nat) (fn n (Ref id n))))";
    assert(space_admit_atom(&space, NULL, parse(fixture, row)));
    TmProgram *next = tm_program(ctx, &space);
    assert(next && !next->error);
    episode = cetta_eval_episode_begin(NULL, fuel);
    episode.count_steps = true;
    opened_places = 0;
    RelayJudgment admitted = relay_judge(next, work, &episode, unit, NULL, NULL, RELAY_SYNTHESIZE, NULL);
    assert(admitted.steps == episode.steps_spent);
    if (episode.completion == CETTA_EVAL_INCOMPLETE_FUEL) {
        assert(admitted.outcome == CETTA_NIK_OUTCOME_INCOMPLETE);
        assert(admitted.steps == (uint64_t)fuel);
    } else if (mode == WRONG_BODY || mode == WRONG_TYPE) {
        assert(admitted.outcome == CETTA_NIK_OUTCOME_REFUTED && tm_named(admitted.declaration, "f"));
    } else {
        assert(episode.completion == CETTA_EVAL_COMPLETE);
        assert(admitted.outcome == CETTA_NIK_OUTCOME_ESTABLISHED);
        assert((opened_places == 0) == (mode == SUBMITTED || mode == OPAQUE));
        episode = cetta_eval_episode_begin(NULL, -1);
        Atom *call = parse(fixture, "(Ref f zero)");
        RelayJudgment again = relay_judge(next, work, &episode, call, NULL, NULL, RELAY_NORMALIZE, NULL);
        assert(again.outcome == CETTA_NIK_OUTCOME_ESTABLISHED);
        assert(atom_eq(again.normal, parse(fixture, mode == OPAQUE ? "(App (Ref f) zero)" : "zero")));
    }
    arena_reset(work, mark);
    space_free(&space);
    return admitted.steps;
}

static void checked_extensions(Fixture *fixture) {
    assert(tm_runtime(&fixture->runtime.libraries));
    uint64_t cost = publish_checked(fixture, COLD, -1);
    assert(cost > 1 && cost < INT32_MAX);
    assert(publish_checked(fixture, SUBMITTED, -1) == cost);
    for (int i = 0; i <= (int)cost; ++i)
        assert(publish_checked(fixture, SUBMITTED, i) == (uint64_t)i);
    publish_checked(fixture, WRONG_BODY, -1);
    publish_checked(fixture, WRONG_TYPE, -1);
    publish_checked(fixture, NEW_PREFIX, -1);
    publish_checked(fixture, OPAQUE, -1);
}

/* A paused search goes on beside a space that it links only while that space
 * stays, whatever was added to its own meanwhile. */
static void relay_shared_terms(Fixture *fixture) {
    assert(tm_runtime(&fixture->runtime.libraries));
    TmProgram *program = tm_bare_program(&fixture->runtime.libraries);
    assert(program);
    /* Keep the native binding signature. This judgment over primitive
     * numbers has no dependencies on a release's bundled declarations. */
    TmProgram arithmetic = {.relay = true, .binders = program->binders};
    Arena *a = &fixture->source, *work = &fixture->output;
    Atom *pair = atom_symbol(a, "Pair"), *sigma = atom_symbol(a, "Sigma");
    Atom *number_type = atom_symbol(a, "Number"), *leaf = atom_int(a, 1);
    Atom *term = leaf, *type = number_type;
    for (unsigned n = 0; n <= 18; ++n) {
        /* Elaboration visits two internal trees. Forming a Sigma,
         * normalizing its fields and checking the Pair have independent
         * recurrences. The logical debit is for every occurrence. */
        int cost = ((14 + 2 * (int)n) << n) - 6;
        int first = n < 5 ? 0 : cost - 1;
        for (int fuel = first; fuel <= cost + 1; ++fuel) {
            CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, fuel);
            ArenaMark mark = arena_mark(work);
            RelayJudgment j = relay_judge(&arithmetic, work, &episode, term, type,
                                          NULL, RELAY_SYNTHESIZE, NULL);
            assert(j.steps == (uint64_t)(fuel < cost ? fuel : cost));
            assert(episode.steps_spent == j.steps);
            assert(episode.budget_remaining + j.steps == (uint64_t)fuel);
            if (fuel < cost) {
                assert(episode.completion == CETTA_EVAL_INCOMPLETE_FUEL);
                assert(j.outcome == CETTA_NIK_OUTCOME_INCOMPLETE);
            } else {
                assert(episode.completion == CETTA_EVAL_COMPLETE);
                assert(j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED);
                assert(j.type == type);
            }
            arena_reset(work, mark);
        }
        term = atom_expr3(a, pair, term, term);
        type = atom_expr3(a, sigma, type, type);
    }

    /* At two supplied arguments the last binder takes 9 and the first
     * borrows the surrounding variable. Every completed comparison
     * returns only the original type or the refusal. No instantiation
     * is needed after it returns, including between opposite answers. */
    Atom *body = parse(fixture, "(idx 1)");
    Atom *bound = parse(fixture, "(idx 0)");
    Atom *nine = atom_int(a, 9);
    Atom *application = atom_symbol(a, "App"), *lambda = atom_symbol(a, "Lam");
    Atom *fn = atom_expr3(a, lambda, number_type, atom_expr3(a, lambda, number_type, body));
    Atom *expr = atom_expr2(a, lambda, atom_expr3(a, application,
        atom_expr3(a, application, fn, bound), nine));
    Atom *goal = parse(fixture, "(Pi Number Number)");
    Atom *keep = atom_expr2(a, lambda, bound);
    Atom *change = atom_expr2(a, lambda, nine);
    ArenaMark mark = arena_mark(work);
    observed_body = body;
    for (unsigned i = 0; i < 16; ++i) {
        bool ok = (i & 1u) == 0;
        CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, -1);
        observed_batches = 0;
        RelayJudgment judged = relay_judge(&arithmetic, work, &episode, expr, goal, ok ? keep : change,
                                            RELAY_SYNTHESIZE, NULL);
        assert(episode.completion == CETTA_EVAL_COMPLETE && observed_batches);
        if (ok) assert(judged.outcome == CETTA_NIK_OUTCOME_ESTABLISHED && judged.type == goal);
        else assert(judged.outcome == CETTA_NIK_OUTCOME_REFUTED &&
                    judged.reason && !strcmp(judged.reason, "not-convertible"));
        assert(arena_at_mark(work, mark));
    }
    observed_body = NULL;

    /* Both lambdas borrow the very same syntax, including the nested
     * request to check index zero against Number. Only its binder changes. */
    Atom *index = parse(fixture, "(idx 0)");
    Atom *annotated = atom_expr3(a, atom_symbol(a, "Ann"), number_type, index);
    Atom *lam = atom_expr2(a, atom_symbol(a, "Lam"), annotated);
    Atom *p = atom_expr3(a, pair, lam, lam);
    Atom *pi = atom_symbol(a, "Pi"), *boolean = atom_symbol(a, "Bool");
    Atom *left = atom_expr3(a, pi, number_type, number_type);
    Atom *right = atom_expr3(a, pi, boolean, number_type);
    Atom *at[] = { left, right, number_type };
    for (unsigned i = 0; i < 3; ++i) {
        CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, -1);
        Atom *goal = atom_expr3(a, sigma, left, at[i]);
        Atom *subject = i < 2 ? p : atom_expr3(a, pair, lam, annotated);
        RelayJudgment j = relay_judge(program, work, &episode, subject, goal, NULL,
                                      RELAY_SYNTHESIZE, NULL);
        assert(episode.completion == CETTA_EVAL_COMPLETE);
        if (!i) {
            assert(j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED && j.type == goal);
        } else {
            assert(j.outcome == CETTA_NIK_OUTCOME_REFUTED && j.reason);
            assert(!strcmp(j.reason, i == 1 ? "type-mismatch" : "unbound-index"));
        }
    }

    /* A different second parameter of the same request is a different key. */
    Atom *refl = atom_expr2(a, atom_symbol(a, "Refl"), leaf);
    term = atom_expr3(a, pair, refl, refl);
    type = parse(fixture, "(Sigma (Id Number 1 1) (Id Number 1 2))");
    CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, -1);
    RelayJudgment j = relay_judge(program, work, &episode, term, type, NULL,
                                  RELAY_SYNTHESIZE, NULL);
    assert(episode.completion == CETTA_EVAL_COMPLETE);
    assert(j.outcome == CETTA_NIK_OUTCOME_REFUTED && j.reason && !strcmp(j.reason, "endpoints"));
}

/* Three logical choices, only the first ready. A count may inspect the
 * suffix but cannot consume it. Each later delivery prepares at most one
 * next occurrence, even across a universe collection. */
static void bounded_reads(Fixture *fixture) {
    CettaRuntimeSession *s = &fixture->runtime;
    CettaLibraryContext *ctx = &s->libraries;
    define(fixture, "(cost a 7)");
    define(fixture, "(cost b 8)");
    define(fixture, "(cost a 7)");
    define(fixture, "(cost a 9)");
    successful_scan_binds = consumed_bindings = 0;
    /* Relay looks up &self directly. tMeTTa includes the symbol call. */
    int select_cost = ctx->session.language_id == CETTA_LANGUAGE_RELAY ? 3 : 4;
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(ctx, &s->space, &s->registry, &fixture->output,
        parse(fixture, "(match &self (cost a $x) $x)"), select_cost, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && result.steps_spent == (uint64_t)select_cost);
    assert(!result.results.len && result.frontier);
    assert(successful_scan_binds == 1 && consumed_bindings == 1);
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(ctx, result.frontier, &info));
    assert(info.runnable == 3 && !info.completed && !info.suspended);
    unsigned first_count = successful_scan_binds;
    assert(cetta_tmetta_frontier_info(ctx, result.frontier, &info));
    assert(successful_scan_binds == first_count && consumed_bindings == 1);
    Atom *handle = atom_deep_copy(&fixture->retained, result.frontier);
    assert(handle);
    TermUniverse *u = cetta_library_context_universe(ctx);
    term_universe_set_collection_mode(u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    for (unsigned i = 0; i < 3; ++i) {
        eval_outcome_free(&result);
        arena_reset(&fixture->output, (ArenaMark){0});
        assert(term_universe_collect(u, NULL));
        eval_outcome_init(&result);
        cetta_tmetta_resume(ctx, &s->space, &s->registry, &fixture->output, handle, 1, &result);
        unsigned extra = i == 0 ? 1 : 2;
        assert(result.steps_spent == 1 && successful_scan_binds == first_count + extra);
        assert(consumed_bindings == 1 + extra);
        if (i < 2) {
            assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && !result.results.len);
            assert(cetta_tmetta_frontier_info(ctx, handle, &info));
            assert(info.runnable == 2 - i && info.completed == i + 1);
        }
    }
    assert(result.completion == CETTA_EVAL_COMPLETE && !result.frontier && result.results.len == 3);
    number(result.results.items[0], 9);
    number(result.results.items[1], 7);
    number(result.results.items[2], 7);
    assert(!cetta_tmetta_frontier_info(ctx, handle, &info));
    eval_outcome_free(&result);
}

/* Interrupt the first advance of an already published read. The index
 * has lent the row but its environment has not reached the scheduler. */
static void retry_selection(Fixture *fixture, bool joined) {
    CettaRuntimeSession *s = &fixture->runtime;
    CettaLibraryContext *ctx = &s->libraries;
    CettaNativeMemory *owner = cetta_native_memory_new(UINT64_MAX);
    CettaNativeMemoryScope memory;
    assert(owner);
    cetta_native_memory_enter(&memory, owner);
    define(fixture, "(phase a 31)");
    define(fixture, "(phase a 37)");
    define(fixture, "(phase a 41)");
    if (joined) define(fixture, "(source inlet a)");
    EvalOutcome result;
    eval_outcome_init(&result);
    consumed_bindings = consumed_joins = 0;
    const char *query = joined ? "(match &self (, (source inlet $station) (phase $station $x)) $x)"
                               : "(match &self (phase a $x) $x)";
    int cost = ctx->session.language_id == CETTA_LANGUAGE_RELAY ? 3 : 4;
    cetta_tmetta_eval(ctx, &s->space, &s->registry, &fixture->output,
        parse(fixture, query), cost, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && consumed_bindings == 1);
    assert(consumed_joins == (joined ? 1u : 0u));
    Atom *handle = atom_deep_copy(&fixture->retained, result.frontier);
    assert(handle);
    eval_outcome_free(&result);
    matches_until_refusal = 1;
    eval_outcome_init(&result);
    cetta_tmetta_resume(ctx, &s->space, &s->registry, &fixture->output, handle, 1, &result);
    assert(!matches_until_refusal && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier && consumed_bindings == 1);
    eval_outcome_free(&result);
    cetta_native_memory_clear_failure(owner);
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(ctx, handle, &info));
    assert(info.runnable == 3 && !info.completed && consumed_bindings == 1);
    eval_outcome_init(&result);
    cetta_tmetta_resume(ctx, &s->space, &s->registry, &fixture->output, handle, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && !result.frontier && result.results.len == 3);
    assert(consumed_bindings == 3);
    assert(consumed_joins == (joined ? 3u : 0u));
    number(result.results.items[0], 41);
    number(result.results.items[1], 37);
    number(result.results.items[2], 31);
    eval_outcome_free(&result);
    cetta_native_memory_leave(&memory);
    cetta_native_memory_release(owner);
}

static void retry_stream(Fixture *fixture) { retry_selection(fixture, false); }
static void retry_join(Fixture *fixture) { retry_selection(fixture, true); }

static void choose_suffix(Fixture *fixture) {
    /* No branch per ticket even when all tickets have been inspected.
     * There are also repeated labels and rejected candidates in the pin. */
    for (unsigned i = 0; i < 80; ++i) {
        char row[64];
        snprintf(row, sizeof row, "(sample a %u %u)", i, i);
        define(fixture, row);
        if (i % 3 == 0) define(fixture, "(sample a 0 1)");
    }
    consumed_bindings = 0;
    ask(fixture, "(bind! &read (work:live (match &self (sample a $x $x) $x)))");
    assert(atom_eq(ask(fixture, "(take &read 1 9)"), parse(fixture, "(Page () paused)")));
    assert(consumed_bindings == 1);
    number(ask(fixture, "(size-atom (work:choices &read))"), 80);
    assert(consumed_bindings == 1);
    assert(tm_named(ask(fixture, "(let (InFlight $ticket $code) "
        "(index-atom (work:choices &read) 57) (work:select &read $ticket))"), "selected"));
    assert(consumed_bindings == 3);
    assert(atom_eq(ask(fixture, "(take &read 2 2)"), parse(fixture, "(Page (22 79) more)")));
    assert(consumed_bindings == 4);
    assert(atom_eq(ask(fixture, "(work:view &read)"), parse(fixture, "(Frontier 2 78 0 fifo 11)")));
    assert(tm_named(ask(fixture, "(work:cancel &read)"), "cancelled"));
    assert(consumed_bindings == 4);
}

static void pinned_read_edit(Fixture *fixture) {
    /* A pending solution can be the last reader of an old structural
     * value. Observe the suffix after the live record has disappeared. */
    define(fixture, "(source a (payload left 11))");
    define(fixture, "(source a (payload right 13))");
    consumed_bindings = 0;
    ask(fixture, "(bind! &read (work:live (match &self (source a $x) $x)))");
    assert(atom_eq(ask(fixture, "(take &read 1 9)"), parse(fixture, "(Page () paused)")));
    assert(consumed_bindings == 1);
    ask(fixture, "(remove-atom &self (source a (payload left 11)))");
    ask(fixture, "(add-atom &self (source a (payload new 17)))");
    TermUniverse *u = cetta_library_context_universe(&fixture->runtime.libraries);
    term_universe_set_collection_mode(u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(u, NULL));
    assert(atom_eq(ask(fixture, "(work:view &read)"), parse(fixture, "(Frontier 0 2 0 fifo 9)")));
    assert(atom_eq(ask(fixture, "(take &read 2)"),
                   parse(fixture, "(Page ((payload right 13) (payload left 11)) complete)")));
    assert(consumed_bindings == 2);
}

static void check_join_tail(Fixture *fixture, SpaceMatchJoin *reader,
                            Atom *out, const int *values, size_t count) {
    size_t i = 0;
    uint64_t used = 0;
    for (unsigned attempt = 0; attempt < 100; ++attempt) {
        SpaceMatchProjectionStatus status = space_match_join_advance(reader, 1, &used);
        assert(used <= 1);
        if (status == SPACE_MATCH_PROJECTION_PAUSED) {
            assert(used == 1);
            continue;
        }
        if (status == SPACE_MATCH_PROJECTION_DONE) {
            assert(i == count);
            return;
        }
        assert(status == SPACE_MATCH_PROJECTION_ROW && i < count);
        assert(space_match_join_advance(reader, 1, &used) == status && !used);
        Bindings row;
        assert(space_match_join_bind(reader, NULL, &row));
        number(bindings_apply_graph(&row, &fixture->retained, out), values[i++]);
        bindings_free(&row);
        space_match_join_take(reader);
    }
    assert(false);
}

static void joined_read(Fixture *fixture) {
    define(fixture, "(path a 1)");
    define(fixture, "(path a 2)");
    define(fixture, "(sensor 1 11 11)");
    define(fixture, "(sensor 1 12 12)");
    define(fixture, "(sensor 2 21 21)");
    define(fixture, "(sensor 2 22 22)");
    define(fixture, "(sensor 2 7 9)");
    Atom *legs = parse(fixture, "((path a $x) (sensor $x $y $y))");
    Atom *value = legs->expr.elems[1]->expr.elems[2];
    Space *space = &fixture->runtime.space;
    SpaceMatchJoin *forward = space_match_join_open(space, legs->expr.elems, 2, false);
    SpaceMatchJoin *reverse = space_match_join_open(space, legs->expr.elems, 2, true);
    assert(forward && reverse);
    uint64_t used = 0;
    assert(space_match_join_advance(reverse, 0, &used) == SPACE_MATCH_PROJECTION_PAUSED && !used);
    assert(space_match_join_advance(reverse, 1, &used) == SPACE_MATCH_PROJECTION_PAUSED && used == 1);
    SpaceMatchJoin *between = space_match_join_clone(reverse);
    assert(between);
    assert(space_match_join_advance(reverse, 100, &used) == SPACE_MATCH_PROJECTION_ROW);
    SpaceMatchJoin *held = space_match_join_clone(reverse);
    assert(held);
    space_match_join_take(reverse);
    consumed_bindings = consumed_joins = 0;
    ask(fixture, "(bind! &read (work:live (match &self (, (path a $x) (sensor $x $y $y)) $y)))");
    assert(atom_eq(ask(fixture, "(take &read 1 9)"), parse(fixture, "(Page () paused)")));
    assert(consumed_bindings == 1 && consumed_joins == 1);
    ask(fixture, "(remove-atom &self (sensor 1 11 11))");
    ask(fixture, "(remove-atom &self (sensor 2 21 21))");
    ask(fixture, "(add-atom &self (sensor 1 99 99))");
    TermUniverse *u = cetta_library_context_universe(&fixture->runtime.libraries);
    term_universe_set_collection_mode(u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(u, NULL));
    const int asc[] = {11, 12, 21, 22}, desc[] = {22, 21, 12, 11};
    check_join_tail(fixture, reverse, value, desc + 1, 3);
    space_match_join_free(reverse);
    check_join_tail(fixture, between, value, desc, 4);
    check_join_tail(fixture, held, value, desc, 4);
    check_join_tail(fixture, forward, value, asc, 4);
    space_match_join_free(held);
    space_match_join_free(between);
    space_match_join_free(forward);
    number(ask(fixture, "(size-atom (work:choices &read))"), 4);
    assert(consumed_joins == 1);
    assert(tm_named(ask(fixture, "(let (InFlight $id $next) (index-atom (work:choices &read) 2)"
                                  " (work:select &read $id))"), "selected"));
    assert(consumed_joins == 3);
    assert(atom_eq(ask(fixture, "(take &read 4)"), parse(fixture, "(Page (12 22 21 11) complete)")));
    assert(consumed_joins == 4);
}

static void he_scan(Fixture *fixture) {
    define(fixture, "(cost a 9)");
    successful_scan_binds = 0;
    number(ask(fixture, "(match &self (cost a $x) $x)"), 9);
    assert(successful_scan_binds == 1);
    define(fixture, "(path harbour a)");
    joined_bindings = 0;
    number(ask(fixture, "(match &self (, (path harbour $hub) (cost $hub $x)) $x)"), 9);
    assert(joined_bindings == 1);
}

static void join_admission_changes(Fixture *fixture) {
    Space *space = &fixture->runtime.space;
    define(fixture, "(path a 1)");
    define(fixture, "(sensor 1 11)");
    define(fixture, "(sensor 1 12)");
    Atom *legs = parse(fixture, "((path a $x) (sensor $x $y))");
    Atom **patterns = legs->expr.elems;
    /* A successful traversal can certify slots for the same head and
     * arity. Appending a structured cell must still decline the join. */
    SpaceMatchJoin *first = space_match_join_open(space, patterns, 2, true);
    assert(first);
    space_match_join_free(first);
    ask(fixture, "(add-atom &self (sensor 1 (tag 13)))");
    assert(!space_match_join_open(space, patterns, 2, true));
    /* An unordered removal moves the last row into a certified slot. */
    ask(fixture, "(remove-atom &self (sensor 1 11))");
    assert(!space_match_join_open(space, patterns, 2, false));
    ask(fixture, "(remove-atom &self (sensor 1 (tag 13)))");
    ask(fixture, "(add-atom &self (sensor 1 14))");
    SpaceMatchJoin *late = space_match_join_open(space, patterns, 2, false);
    assert(late);
    const int asc[] = {12, 14};
    check_join_tail(fixture, late, patterns[1]->expr.elems[2], asc, 2);
    space_match_join_free(late);
    /* A stored variable can meet a read that used to contain only scalars. */
    define(fixture, "(sensor 1 $reading)");
    assert(!space_match_join_open(space, patterns, 2, true));

    define(fixture, "(cost 1 4)");
    Atom *other = parse(fixture, "((path a $x) (cost $x $y))");
    SpaceMatchJoin *known = space_match_join_open(space, other->expr.elems, 2, false);
    assert(known);
    space_match_join_free(known);
    define(fixture, "($head 1 6)");
    assert(!space_match_join_open(space, other->expr.elems, 2, true));
}

static void paused_beside_linked_space(Fixture *fixture) {
    relay_shared_terms(fixture);
    Space linked;
    assert(space_try_init_with_universe(&linked,
        cetta_library_context_universe(&fixture->runtime.libraries)));
    assert(space_admit_atom(&linked, NULL, parse(fixture, "(p a 3)")));
    assert(space_add_dependency(&fixture->runtime.space, &linked));
    define(fixture, "(p a 1)");
    define(fixture, "(p a 2)");
    Atom *revalidated = atom_symbol(&fixture->source, "revalidated");
    for (unsigned changed = 0; changed < 2; ++changed) {
        ask(fixture, "(bind! &paused (search (match &self (p a $x) $x)))");
        ask(fixture, "(take &paused 1)");
        define(fixture, "(other (thing))");
        assert(atom_eq(ask(fixture, "(work:revalidate &paused)"), revalidated));
        define(fixture, "(other (thing))");
        if (changed) assert(space_admit_atom(&linked, NULL, parse(fixture, "(p a 4)")));
        bool resumes = atom_eq(ask(fixture, "(work:revalidate &paused)"), revalidated);
        assert(resumes == !changed);
        if (resumes) assert(atom_eq(ask(fixture, "(let (Page $rest complete) (take &paused 9) (size-atom $rest))"),
                                    atom_int(&fixture->source, 2)));
    }
    space_free(&linked);
}

static void escaped_answers(Fixture *fixture) {
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Atom *handle = ask(fixture, "(collapse (superpose (7 7 8)))");
    TmAnswers *answers = tm_answers_get(context, handle);
    assert(answers && answers->bank.len == 3);
    for (CettaIndex i = 0; i < answers->bank.len; ++i)
        assert(answer_bank_get(&answers->bank, i)->result->arena_id == answers->storage->arena.identity);
    Atom *constrained = ask(fixture, "(collapse (chain (unify $x 0) $_ 7))");
    TmAnswers *captured = tm_answers_get(context, constrained);
    assert(captured && captured->bank.len == 1);
    const AnswerRecord *record = answer_bank_get(&captured->bank, 0);
    BindingsIterator iterator = {.bindings = &record->bindings};
    Binding binding;
    Atom *variable = NULL;
    while (bindings_iterator_next(&iterator, &binding)) {
        Atom *image = bindings_apply_value(&record->bindings, &fixture->retained, binding.value);
        if (image && image->kind == ATOM_GROUNDED && image->ground.gkind == GV_INT && image->ground.ival == 0) {
            variable = atom_var_with_id(&fixture->source, "captured", binding.var_id); break;
        }
    }
    assert(variable);
    Atom *conflict = atom_expr3(&fixture->source, atom_symbol(&fixture->source, "unify"), variable,
        atom_int(&fixture->source, 1));
    Atom *reflect = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "reflect"), constrained);
    Atom *branch = atom_expr(&fixture->source, (Atom *[]){atom_symbol(&fixture->source, "chain"),
        conflict, atom_var_with_id(&fixture->source, "unused", fresh_var_id()), reflect}, 4);
    Atom *collect = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "collapse"), branch);
    number(ask_atom(fixture, atom_expr2(&fixture->source, atom_symbol(&fixture->source, "count"), collect)), 0);
    /* Reclaim another query's builders while the escaped records remain live. */
    for (unsigned i = 0; i < 24; ++i) {
        Atom *again = ask(fixture, "(collapse (collapse (superpose (a a b))))");
        assert(tm_answers_get(context, again));
        assert(tm_answers_get(context, handle)->bank.len == 3);
    }
    Atom *thunks = ask(fixture, "(collapse (delay (superpose (0 1))))");
    TmAnswers *saved = tm_answers_get(context, thunks);
    assert(saved && saved->bank.len == 1);
    assert(prime_need_snapshot_present(bindings_need_view(&answer_bank_get(&saved->bank, 0)->bindings)));
    Atom *reopen = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "reflect"), thunks);
    Atom *query = parse(fixture, "(let $t placeholder (let $a (force $t) (let $b (force $t) (Pair $a $b))))");
    query = atom_expr(&fixture->source, (Atom *[]){query->expr.elems[0], query->expr.elems[1], reopen, query->expr.elems[3]}, 4);
    EvalOutcome result;
    eval_outcome_init(&result);
    eval_top_with_registry_outcome(&fixture->runtime.space, &fixture->output, &fixture->source,
        &fixture->runtime.registry, query, &result, NULL, NULL);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 2);
    for (CettaIndex i = 0; i < result.results.len; ++i) {
        Atom *pair = result.results.items[i];
        assert(pair->kind == ATOM_EXPR && pair->expr.len == 3 && atom_eq(pair->expr.elems[1], pair->expr.elems[2]));
    }
    eval_outcome_free(&result);
}

static void counted_query_captures(Fixture *fixture) {
    for (unsigned i = 0; i < 2; ++i) {
        define(fixture, "(probe-edge a b)");
        define(fixture, "(= (query-edge $tag) (match &self (probe-edge $tag $field) $field))");
    }
    /* Export the caller's activated slot together with the bag it captured. */
    Atom *pair = ask(fixture, "(let $s (reify (query-edge $capture)) (Pair (hold $capture) $s))");
    assert(pair->kind == ATOM_EXPR && pair->expr.len == 3);
    Atom *capture = pair->expr.elems[1];
    assert(capture->kind == ATOM_VAR);
    TmAnswers *bag = tm_answers_get(&fixture->runtime.libraries, pair->expr.elems[2]);
    assert(bag && !bag->ordered && bag->bank.len == 4);
    for (CettaIndex i = 0; i < bag->bank.len; ++i) {
        const AnswerRecord *atom = answer_bank_get(&bag->bank, i);
        Bindings caller;
        bindings_init(&caller);
        Atom *result = NULL;
        assert(tm_answer_open(&fixture->retained, atom, &caller, &result) == 1);
        assert(tm_named(bindings_apply_graph(&caller, &fixture->retained, result), "b"));
        assert(tm_named(bindings_apply_graph(&caller, &fixture->retained, capture), "a"));
        bindings_free(&caller);
    }
}

static void compiled_sharing(Fixture *fixture) {
    Arena *a = &fixture->source;
    TmText p = {0};
    arena_init_detached(&p.arena);
    Atom *part[257];
    part[0] = atom_symbol(a, "row");
    for (unsigned i = 1; i < 256; ++i) part[i] = atom_int(a, i);
    part[256] = part[1];
    TmCode *shared = tm_compile(&p, part[1]);
    Atom *tuple = atom_expr(a, part, 257);
    TmCode *row = tm_compile(&p, tuple);
    assert(row && row->children[0] == shared && row->children[255] == shared);
    assert(tm_compile(&p, tuple) == row);
    /* A separately allocated equal leaf is not this occurrence. */
    Atom copy = *part[1];
    TmCode *other = tm_compile(&p, &copy);
    assert(other && other != shared);
    /* A back edge must fail without leaving a stale entry or losing
     * the older row. Repair the input and retry at the same address. */
    Atom loop = *tuple;
    Atom *fields[] = {part[0], row->source, &loop};
    loop.expr.elems = fields;
    loop.expr.len = 3;
    assert(!tm_compile(&p, &loop));
    fields[2] = part[1];
    TmCode *fixed = tm_compile(&p, &loop);
    assert(fixed && fixed->children[0] == row && fixed->children[1] == shared);
    tm_text_dispose(&p);
}

static void shared_dag(Fixture *fixture) {
    Atom *leaf = atom_var_with_id(&fixture->source, "dag", fresh_var_id());
    Atom *node = leaf;
    for (unsigned i = 0; i < 40; ++i)
        node = atom_expr3(&fixture->source, atom_symbol(&fixture->source, "Node"), node, node);
    Atom *held = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "hold"), node);
    Atom *alternatives = atom_expr3(&fixture->source, atom_symbol(&fixture->source, "amb"), held, held);
    Atom *reified = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "reify"), alternatives);
    Atom *serialized = atom_expr3(&fixture->source, atom_symbol(&fixture->source, "serialize"),
        atom_symbol(&fixture->source, "canonical"), reified);
    TmAnswers *ordered = tm_answers_get(&fixture->runtime.libraries, ask_atom(fixture, serialized));
    assert(ordered && ordered->ordered && ordered->bank.len == 2);
    assert(atom_eq(answer_bank_get(&ordered->bank, 0)->result, answer_bank_get(&ordered->bank, 1)->result));
    Atom *result = ask_atom(fixture, held);
    for (unsigned i = 0; i < 40; ++i) {
        assert(result->kind == ATOM_EXPR && result->expr.len == 3 && result->expr.elems[1] == result->expr.elems[2]);
        result = result->expr.elems[1];
    }
    assert(result->kind == ATOM_VAR);
}

static void retained_frontiers(Fixture *fixture) {
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    TermUniverse *universe = cetta_library_context_universe(context);
    Arena input;
    arena_init_detached(&input);
    Atom **forms = NULL;
    assert(parse_metta_text(
        "(chain (add-atom &self frontier-write) $_ "
        "(reify (amb (reify (superpose (7 7))) 8)))", &input, &forms) == 1);
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output, forms[0], 0, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && result.results.len == 0);
    Atom *paused = atom_deep_copy(&fixture->retained, result.frontier);
    assert(paused);
    free(forms);
    arena_free(&input);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});

    term_universe_set_collection_mode(universe, TERM_UNIVERSE_COLLECTION_RECLAIM);
    bool collecting_nested = false;
    for (unsigned i = 0; i < 64; ++i) {
        assert(term_universe_collect(universe, NULL));
        CettaTmettaFrontier info;
        assert(cetta_tmetta_frontier_info(context, paused, &info) && info.runnable);
        collecting_nested |= info.collecting == 2;
        eval_outcome_init(&result);
        cetta_tmetta_resume(context, root, registry, &fixture->output, paused, 1, &result);
        if (result.completion == CETTA_EVAL_COMPLETE) break;
        assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL &&
            result.frontier && result.results.len == 0);
        eval_outcome_free(&result);
        arena_reset(&fixture->output, (ArenaMark){0});
    }
    assert(collecting_nested && result.completion == CETTA_EVAL_COMPLETE);
    assert(!result.frontier && result.results.len == 1);
    TmAnswers *outer = tm_answers_get(context, result.results.items[0]);
    assert(outer && outer->bank.len == 2);
    bool saw_inner = false, saw_eight = false;
    for (CettaIndex i = 0; i < outer->bank.len; ++i) {
        Atom *value = answer_bank_get(&outer->bank, i)->result;
        TmAnswers *inner = tm_answers_get(context, value);
        if (inner) {
            assert(inner->bank.len == 2);
            number(answer_bank_get(&inner->bank, 0)->result, 7);
            number(answer_bank_get(&inner->bank, 1)->result, 7);
            saw_inner = true;
        } else {
            number(value, 8);
            saw_eight = true;
        }
    }
    assert(saw_inner && saw_eight);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
    number(ask(fixture, "(count (reify (match &self frontier-write seen)))"), 1);
    CettaTmettaFrontier info;
    assert(!cetta_tmetta_frontier_info(context, paused, &info));

    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(reify (amb ready (if $open yes no)))"), -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED &&
        result.results.len == 0 && result.frontier);
    assert(cetta_tmetta_frontier_info(context, result.frontier, &info) &&
        info.suspended == 1 && info.runnable == 0 && info.collecting == 1);
    paused = result.frontier;
    eval_outcome_free(&result);
    define(fixture, "(= (changed) 1)");
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED &&
        result.results.len == 0 && !result.frontier);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});

    CettaEvalCancellationScope scope;
    _Atomic bool cancelled = true;
    eval_cancellation_enter(&scope, &cancelled);
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(count (reify (superpose (a a b))))"), -1, &result);
    eval_cancellation_leave(&scope);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_CANCELLED &&
        result.frontier && !result.results.len);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    number(result.results.items[0], 3);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void ordered_answers(Fixture *fixture) {
    /* Equal values that say different things about a name of the reader. */
    const char *producers[] = {
        "(amb (unify $first 1 answer none) (unify $first 0 answer none))",
        "(amb (unify $renamed 0 answer none) (unify $renamed 1 answer none))"
    };
    CettaLibraryContext *context = &fixture->runtime.libraries;
    for (size_t i = 0; i < 2; ++i) {
        char expression[256];
        snprintf(expression, sizeof expression, "(serialize canonical (reify %s))", producers[i]);
        TmAnswers *answers = tm_answers_get(context, ask(fixture, expression));
        assert(answers && answers->ordered && answers->bank.len == 2);
        for (CettaIndex j = 0; j < 2; ++j) {
            const AnswerRecord *record = answer_bank_get(&answers->bank, j);
            BindingsIterator iterator = {.bindings = &record->bindings};
            Binding binding;
            assert(bindings_iterator_next(&iterator, &binding));
            number(bindings_apply_value(&record->bindings, &fixture->retained, binding.value), (int64_t)j);
            assert(!bindings_iterator_next(&iterator, &binding));
        }
    }
    Atom *tail = ask(fixture, "(cdr-atom (serialize canonical (reify (superpose (30 10 20)))))");
    TmAnswers *view = tm_answers_get(context, tail);
    assert(view && view->bank.len == 2 && view->backing);
    assert(term_universe_collect(cetta_library_context_universe(context), NULL));
    Atom *first = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "car-atom"), tail);
    number(ask_atom(fixture, first), 20);
}

static void canonical_residuals(Fixture *fixture) {
    Arena *arena = &fixture->source;
    Atom *arguments = parse(fixture, "(args $x $y)");
    Atom *x = arguments->expr.elems[1], *y = arguments->expr.elems[2];
    Atom *r = atom_symbol(arena, "r"), *s = atom_symbol(arena, "s");
    Atom *r_open = atom_expr2(arena, r, x), *s_open = atom_expr2(arena, s, y);
    Atom *r_a = parse(fixture, "(r a)"), *r_b = parse(fixture, "(r b)");
    Atom *s_c = parse(fixture, "(s c)");
    Atom *value = atom_symbol(arena, "answer");
    CettaIndex reference[2];
    for (unsigned permutation = 0; permutation < 2; ++permutation) {
        TmAnswers answers = {0};
        answer_bank_init(&answers.bank);
        Bindings first, second;
        bindings_init(&first);
        bindings_init(&second);
        if (permutation) {
            assert(bindings_add_constraint(&first, s_c, s_open));
            assert(bindings_add_constraint(&first, r_a, r_open));
        } else {
            assert(bindings_add_constraint(&first, r_open, r_a));
            assert(bindings_add_constraint(&first, s_open, s_c));
        }
        assert(bindings_add_constraint(&second, r_open, r_b));
        assert(bindings_add_constraint(&second, s_open, s_c));
        assert(first.eq_len == 2 && second.eq_len == 2);
        assert(answer_bank_add(&answers.bank, value, &first, NULL, NULL));
        assert(answer_bank_add(&answers.bank, value, &second, NULL, NULL));
        CettaIndex order[2];
        assert(tm_answers_canonical_order(&fixture->runtime.libraries,
            &fixture->retained, &answers, order) == 1);
        if (permutation)
            assert(order[0] == reference[0] && order[1] == reference[1]);
        else {
            reference[0] = order[0];
            reference[1] = order[1];
        }
        assert(answer_bank_get(&answers.bank, 0)->bindings.eq_len == 2);
        bindings_free(&first);
        bindings_free(&second);
        answer_bank_free(&answers.bank);
    }
}

static void wake_inputs(Fixture *fixture) {
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Arena *output = &fixture->output;
    Atom *source = parse(fixture, "(chain (add-atom &self wake-marker) $_ "
        "(reify (amb ready (amb (if $a yes no) (if $b later no)))))");
    Atom *choice = source->expr.elems[3]->expr.elems[1]->expr.elems[2];
    Atom *a = choice->expr.elems[1]->expr.elems[1];
    Atom *b = choice->expr.elems[2]->expr.elems[1];
    Atom *truth = atom_bool(&fixture->source, true);
    Atom *unrelated = atom_var_with_literal(&fixture->source, "a", fresh_var_id());
    CettaTmettaFrontier info;
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    Atom *paused = result.frontier;
    eval_outcome_free(&result);
    assert(cetta_tmetta_frontier_info(context, paused, &info) && info.suspended == 2);

    eval_outcome_init(&result);
    assert(!cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, unrelated, truth, -1, &result));
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
    eval_outcome_free(&result);

    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, a, truth, 0, &result) == 1);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && !result.results.len);
    assert(cetta_tmetta_frontier_info(context, paused, &info) &&
        info.suspended == 1 && info.runnable == 1);
    eval_outcome_free(&result);

    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, b, truth, -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *answers = tm_answers_get(context, result.results.items[0]);
    assert(answers && answers->bank.len == 3);
    assert(tm_named(answer_bank_get(&answers->bank, 0)->result, "ready"));
    assert(tm_named(answer_bank_get(&answers->bank, 1)->result, "later"));
    assert(tm_named(answer_bank_get(&answers->bank, 2)->result, "yes"));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
    number(ask(fixture, "(count (reify (match &self wake-marker hit)))"), 1);

    /* A demanded contextual application waits on its head. A closure
     * ignoring its parameter can finish without ever learning that input. */
    define(fixture, "(= (wake-color) blue)");
    source = parse(fixture, "(chain (add-atom &self before-force) $_ (run (ctx $head $arg)))");
    Atom *application = source->expr.elems[3]->expr.elems[1];
    Atom *head = application->expr.elems[1];
    Atom *argument = application->expr.elems[2];
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(!cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, argument, truth, -1, &result));
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    Atom *closure = parse(fixture, "(Contextual 1 (lam (wake-color)))");
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, head, closure, -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(tm_named(result.results.items[0], "blue"));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
    number(ask(fixture, "(count (reify (match &self before-force seen)))"), 1);

    /* The empty arm waits for the last alternative and sees the input
     * used to resolve it. Resuming must not re-enter the producer. */
    source = parse(fixture, "(case (chain (add-atom &self case-marker) $_ "
        "(if $gate (empty) yielded)) ((Empty $gate) ($value $value)))");
    Atom *gate = source->expr.elems[1]->expr.elems[3]->expr.elems[1];
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, gate, truth, -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(atom_eq(result.results.items[0], truth));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
    number(ask(fixture, "(count (reify (match &self case-marker hit)))"), 1);

    source = parse(fixture, "(filter-atom (one two) $item "
        "(chain (add-atom &self (visited $item)) $_ $accept))");
    Atom *accept = source->expr.elems[3]->expr.elems[3];
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, accept, truth, -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(atom_eq(result.results.items[0], parse(fixture, "(one two)")));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
    number(ask(fixture, "(count (reify (match &self (visited one) hit)))"), 1);
    number(ask(fixture, "(count (reify (match &self (visited two) hit)))"), 1);

    source = parse(fixture, "(chain (unify $alias $input) $_ (+ $alias 1))");
    Atom *input = source->expr.elems[1]->expr.elems[2];
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, input, atom_int(&fixture->source, 5), -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    number(result.results.items[0], 6);
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});

    source = parse(fixture, "(let $local $input (if $local yes no))");
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(!cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, source->expr.elems[1], truth, -1, &result));
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(context, root, registry, output,
        paused, source->expr.elems[2], truth, -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(tm_named(result.results.items[0], "yes"));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
}

static void publication_failure(Fixture *fixture, bool all) {
    ask(fixture, "(bind! &left (new-space))");
    ask(fixture, "(bind! &right (new-space))");
    ask(fixture, "(add-atom &left first)");
    ask(fixture, "(add-atom &right second)");
    if (all) {
        ask(fixture, "(add-atom &left (item 1))");
        ask(fixture, "(add-atom &left (item 2))");
    }
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Space *left = resolve_space(registry, parse(fixture, "&left"));
    Space *right = resolve_space(registry, parse(fixture, "&right"));
    assert(left && right);
    SpaceReadToken before_left = space_read_token(left), before_right = space_read_token(right);
    EvalOutcome result;
    eval_outcome_init(&result);
    answers_refused = false;
    refuse_answers = true;
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, all
            ? "(transform &left (, (take first) (take &right second) (all (item $x))) (done $x))"
            : "(transform &left (, (take first) (take &right second)) done)"),
        -1, &result);
    refuse_answers = false;
    assert(answers_refused && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    assert(space_read_token_matches_live_space(before_left, left));
    assert(space_read_token_matches_live_space(before_right, right));
    Atom *paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *output = tm_answers_get(context, result.results.items[0]);
    assert(output && output->bank.len == (all ? 2u : 1u));
    assert(space_length64(left) == (all ? 4u : 1u));
    if (all) {
        assert(!atom_eq(answer_bank_get(&output->bank, 0)->result, answer_bank_get(&output->bank, 1)->result));
    } else assert(tm_named(space_get_at64(left, 0), "done"));
    assert(space_length64(right) == 0);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
    if (all) number(ask(fixture, "(count (reify (match &left (done $x) $x)))"), 2);
}

static void collection_publication_failure(Fixture *fixture) {
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    EvalOutcome result;
    eval_outcome_init(&result);
    answers_refused = false;
    refuse_answers = true;
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(reify (amb (chain (unify $x 1) $_ hit) "
                      "(chain (unify $x 2) $_ hit)))"), -1, &result);
    refuse_answers = false;
    assert(answers_refused && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY &&
        !result.results.len && result.frontier);
    Atom *paused = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *answers = tm_answers_get(context, result.results.items[0]);
    assert(answers && answers->bank.len == 2);
    for (CettaIndex i = 0; i < 2; ++i) {
        const AnswerRecord *record = answer_bank_get(&answers->bank, i);
        BindingsIterator it = {.bindings = &record->bindings};
        Binding binding;
        bool found = false;
        while (bindings_iterator_next(&it, &binding)) {
            Atom *value = bindings_apply_value(&record->bindings, &fixture->output, binding.value);
            if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT) {
                assert(value->ground.ival == (int64_t)i + 1);
                found = true;
            }
        }
        assert(found && tm_named(record->result, "hit"));
    }
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void capture_publication_failure(Fixture *fixture) {
    ask(fixture, "(bind! &capture-src (new-space))");
    ask(fixture, "(bind! &capture-dst (new-space))");
    ask(fixture, "(add-atom &capture-src (capture ($x $y) (claim $x $y)))");
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Space *source = resolve_space(registry, parse(fixture, "&capture-src"));
    Space *destination = resolve_space(registry, parse(fixture, "&capture-dst"));
    assert(source && destination);
    SpaceReadToken before_source = space_read_token(source), before_destination = space_read_token(destination);
    ArenaMark before_knowledge = arena_mark(&context->tmetta_runtime->knowledge);
    capture_copy_arena = &context->tmetta_runtime->knowledge;
    capture_copies_until_refusal = 2;
    capture_copy_refused = false;
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(transform &capture-src (take (claim a b)) accepted &capture-dst)"),
        -1, &result);
    capture_copy_arena = NULL;
    capture_copy_session = NULL;
    assert(capture_copy_refused && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    assert(space_read_token_matches_live_space(before_source, source));
    assert(space_read_token_matches_live_space(before_destination, destination));
    assert(arena_at_mark(&context->tmetta_runtime->knowledge, before_knowledge));
    Atom *paused = atom_deep_copy(&fixture->retained, result.frontier);
    assert(paused);
    eval_outcome_free(&result);
    number(ask(fixture, "(count (reify (match &capture-src (claim c d) available)))"), 1);
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(space_length64(source) == 0 && space_length64(destination) == 1);
    assert(tm_named(space_get_at64(destination, 0), "accepted"));
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void capture_read_revalidation(Fixture *fixture) {
    ask(fixture, "(bind! &capture-view (new-space))");
    ask(fixture, "(bind! &capture-tell (new-space))");
    ask(fixture, "(bind! &capture-other (new-space))");
    ask(fixture, "(bind! &capture-receipt (new-space))");
    ask(fixture, "(chain (add-atom &capture-view (capture ($x) (seen $x))) $_ "
                 "(chain (add-atom &capture-tell (capture ($x $y) (link $x $y))) "
                 "$_ (add-atom &capture-tell (capture ($y) (tell $y)))))");
    ask(fixture, "(add-atom &capture-other (capture ($y) (other $y)))");
    number(ask(fixture,
        "(count (transform &capture-tell (read (link (box $y) $y)) linked &capture-receipt))"), 1);
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Space *view = resolve_space(registry, parse(fixture, "&capture-view"));
    assert(view);
    SpaceReadToken version = space_read_token(view);
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(reify (chain (match &capture-view (seen $v) $v) $_ "
                       "(if $waiting yes no)))"), -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    Atom *paused = atom_deep_copy(&fixture->retained, result.frontier);
    assert(paused);
    eval_outcome_free(&result);
    number(ask(fixture, "(count (transform &capture-other (read (other red)) learned &capture-receipt))"), 1);
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    eval_outcome_free(&result);
    number(ask(fixture, "(count (transform &capture-tell (read (tell blue)) learned &capture-receipt))"), 1);
    assert(space_read_token_matches_live_space(version, view));
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED && !result.results.len);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void stored_frame_words(Fixture *fixture) {
    ask(fixture, "(bind! &slot-bank (new-space))");
    ask(fixture, "(add-atom &slot-bank (capture ($shared) (slots $x $x $y $shared)))");
    ask(fixture, "(let $_ (add-atom &slot-bank (slots $x $x $y ordinary)) ())");
    CettaLibraryContext *context = &fixture->runtime.libraries;
    TmAnswers *first = tm_answers_get(context, ask(fixture,
        "(reify (match &slot-bank (slots $a $b $c $d) (record $a $b $c $d)))"));
    TmAnswers *second = tm_answers_get(context, ask(fixture,
        "(reify (match &slot-bank (slots $a $b $c $d) (record $a $b $c $d)))"));
    assert(first && second && first->bank.len == 2 && second->bank.len == 2);
    assert(term_universe_collect(cetta_library_context_universe(context), NULL));
    Atom *captured[2] = {NULL, NULL};
    TmAnswers *bags[] = {first, second};
    for (size_t bag = 0; bag < 2; ++bag) {
        for (CettaIndex atom_index = 0; atom_index < bags[bag]->bank.len; ++atom_index) {
            Atom *record = answer_bank_get(&bags[bag]->bank, atom_index)->result;
            assert(record->kind == ATOM_EXPR && record->expr.len == 5);
            Atom **fields = record->expr.elems;
            assert(atom_eq(fields[1], fields[2]));
            assert(!atom_eq(fields[1], fields[3]));
            if (fields[4]->kind == ATOM_VAR) captured[bag] = record;
        }
    }
    assert(captured[0] && captured[1]);
    Atom **left = captured[0]->expr.elems;
    Atom **right = captured[1]->expr.elems;
    assert(atom_eq(left[4], right[4]));
    assert(!atom_eq(left[1], right[1]) && !atom_eq(left[3], right[3]));
    assert(left[4]->var_id.epoch.word == context->tmetta_runtime->capture_epoch.word);
}

static void wake_guard(Fixture *fixture) {
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Arena *output = &fixture->output;
    for (int permit = 0; permit < 2; ++permit) {
        ask(fixture, "(bind! &gate (new-space))");
        ask(fixture, "(add-atom &gate coin)");
        Space *bank = resolve_space(registry, parse(fixture, "&gate"));
        assert(bank);
        SpaceReadToken unchanged = space_read_token(bank);
        Atom *source = parse(fixture,
            "(transform &gate (, (take coin) (let True (if $permit True False))) paid)");
        Atom *guard = source->expr.elems[2]->expr.elems[2]->expr.elems[2];
        EvalOutcome result;
        eval_outcome_init(&result);
        cetta_tmetta_eval(context, root, registry, output, source, -1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED &&
            result.frontier && !result.results.len);
        assert(space_read_token_matches_live_space(unchanged, bank));
        Atom *paused = result.frontier;
        eval_outcome_free(&result);
        eval_outcome_init(&result);
        assert(cetta_tmetta_resume_with_value(context, root, registry, output,
            paused, guard->expr.elems[1], atom_bool(&fixture->source, permit), -1, &result) == 1);
        assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
        TmAnswers *answers = tm_answers_get(context, result.results.items[0]);
        assert(answers && answers->bank.len == (CettaCount)permit);
        assert(space_length64(bank) == 1);
        assert(tm_named(space_get_at64(bank, 0), permit ? "paid" : "coin"));
        if (!permit) assert(space_read_token_matches_live_space(unchanged, bank));
        eval_outcome_free(&result);
        arena_reset(output, (ArenaMark){0});
    }
}

static void observed_space_revision(Fixture *fixture) {
    ask(fixture, "(add-atom &right seed)");
    CettaLibraryContext *context = &fixture->runtime.libraries;
    Space *root = &fixture->runtime.space;
    Registry *registry = &fixture->runtime.registry;
    Space *left = resolve_space(registry, parse(fixture, "&left"));
    Space *right = resolve_space(registry, parse(fixture, "&right"));
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(context, root, registry, &fixture->output,
        parse(fixture, "(reify (chain (match &right seed ok) $_ (superpose (a b c))))"),
        0, &result);
    Atom *paused = result.frontier;
    assert(paused && result.completion == CETTA_EVAL_INCOMPLETE_FUEL);
    eval_outcome_free(&result);
    CettaTmettaFrontier info;
    bool observed = false;
    for (unsigned i = 0; i < 16 && !observed; ++i) {
        eval_outcome_init(&result);
        cetta_tmetta_resume(context, root, registry, &fixture->output, paused, 1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL);
        assert(cetta_tmetta_frontier_info(context, paused, &info));
        observed = info.observed_spaces == 1;
        eval_outcome_free(&result);
    }
    assert(observed);
    assert(space_admit_atom(left, NULL, parse(fixture, "unrelated")));
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, 1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_FUEL && result.frontier);
    eval_outcome_free(&result);
    assert(space_admit_atom(right, NULL, parse(fixture, "changed")));
    eval_outcome_init(&result);
    cetta_tmetta_resume(context, root, registry, &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED && !result.results.len);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void retained_code_binder(Fixture *fixture) {
    Arena *a = &fixture->source;
    Atom *name = ask(fixture, "(hold $outer)");
    assert(name->kind == ATOM_VAR && !cetta_frame_identity_is_none(name->var_id.epoch));
    Atom *inner = atom_expr(a, (Atom *[]){atom_symbol(a, "let"), name,
        parse(fixture, "(superpose (0 1))"), name}, 4);
    Atom *held = atom_expr2(a, atom_symbol(a, "hold"), inner);
    Atom *code = atom_var_with_literal(a, "code", fresh_var_id());
    Atom *activate = atom_expr(a, (Atom *[]){atom_symbol(a, "let"), code, held,
        atom_expr2(a, atom_symbol(a, "run"), code)}, 4);
    Atom *seed = atom_expr3(a, atom_symbol(a, "unify"), name, atom_int(a, 99));
    Atom *query = atom_expr(a, (Atom *[]){atom_symbol(a, "chain"), seed,
        atom_var_with_literal(a, "unused", fresh_var_id()), activate}, 4);
    EvalOutcome result;
    eval_outcome_init(&result);
    eval_top_with_registry_outcome(&fixture->runtime.space, &fixture->output,
        a, &fixture->runtime.registry, query, &result, NULL, NULL);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 2);
    int64_t first = result.results.items[0]->ground.ival;
    assert(first == 0 || first == 1);
    number(result.results.items[0], first);
    number(result.results.items[1], 1 - first);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static Atom *resume_after_match_refusal(Fixture *fixture, const char *text, unsigned attempts) {
    Atom *source = parse(fixture, text);
    CettaNativeMemory *owner = cetta_native_memory_new(UINT64_MAX);
    CettaNativeMemoryScope memory;
    assert(owner);
    cetta_native_memory_enter(&memory, owner);
    CettaRuntimeSession *session = &fixture->runtime;
    EvalOutcome result;
    eval_outcome_init(&result);
    matches_until_refusal = attempts;
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        &fixture->output, source, -1, &result);
    assert(!matches_until_refusal && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    Atom *paused = result.frontier;
    eval_outcome_free(&result);
    cetta_native_memory_clear_failure(owner);
    eval_outcome_init(&result);
    cetta_tmetta_resume(&session->libraries, &session->space, &session->registry,
        &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    Atom *answer = atom_deep_copy(&fixture->retained, result.results.items[0]);
    assert(answer);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
    cetta_native_memory_leave(&memory);
    cetta_native_memory_release(owner);
    return answer;
}

static void match_capacity_failure(Fixture *fixture) {
    ask(fixture, "(bind! &query-retry (new-space))");
    ask(fixture, "(add-atom &query-retry (atom 7))");
    ask(fixture, "(add-atom &query-retry (atom 8))");
    Atom *bag = resume_after_match_refusal(fixture,
        "(reify (match &query-retry (atom $x) $x))", 2);
    TmAnswers *saved_atoms = tm_answers_get(&fixture->runtime.libraries, bag);
    assert(saved_atoms && saved_atoms->bank.len == 2);
    number(answer_bank_get(&saved_atoms->bank, 0)->result, 8);
    number(answer_bank_get(&saved_atoms->bank, 1)->result, 7);

    /* Interrupt after the first level has forked and one path succeeded. */
    number(resume_after_match_refusal(fixture,
        "(count (reify (match &query-retry (, (atom $x) (atom $y)) (pair $x $y))))", 4), 4);
    number(resume_after_match_refusal(fixture,
        "(count (reify (case (amb 1 2) (($x $x) (Empty 0)))))", 1), 2);

    define(fixture, "(= (budgeted (Tag $x)) match-available)");
    assert(tm_named(resume_after_match_refusal(fixture, "(budgeted (Tag 7))", 1),
                    "match-available"));

    /* Refuse the second scalar binding after the first has been written.
     * The retry keeps both, and exposes no half-open activation: the reader
     * of the collection has both values, so the answer adds none. */
    define(fixture, "(= (budgeted-scalar $x $y) (reify (Pair $x $y)))");
    Atom *result = resume_after_match_refusal(fixture, "(budgeted-scalar 7 8)", 2);
    TmAnswers *answers = tm_answers_get(&fixture->runtime.libraries, result);
    assert(answers && answers->bank.len == 1);
    const AnswerRecord *atom = answer_bank_get(&answers->bank, 0);
    size_t count;
    assert(bindings_current_binding_count(&atom->bindings, &count) && count == 0);
    assert(atom_eq(atom->result, parse(fixture, "(Pair 7 8)")));
}

static void retry_unpublished_read(Fixture *fixture) {
    CettaRuntimeSession *session = &fixture->runtime;
    Atom *named = parse(fixture, "&query-retry");
    Space *atoms = resolve_space(&session->registry, named);
    assert(atoms);
    Atom *source = parse(fixture, "(reify (reify (match &query-retry (atom $x) $x)))");
    CettaNativeMemory *owner = cetta_native_memory_new(UINT64_MAX);
    CettaNativeMemoryScope memory;
    assert(owner);
    cetta_native_memory_enter(&memory, owner);
    EvalOutcome result;
    eval_outcome_init(&result);
    matches_until_refusal = 2;
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        &fixture->output, source, -1, &result);
    assert(!matches_until_refusal && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    Atom *paused = result.frontier;
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(&session->libraries, paused, &info));
    assert(info.collecting == 2 && info.observed_spaces == 0);
    eval_outcome_free(&result);
    cetta_native_memory_clear_failure(owner);
    assert(space_admit_atom(atoms, NULL, parse(fixture, "(atom 9)")));
    eval_outcome_init(&result);
    cetta_tmetta_resume(&session->libraries, &session->space, &session->registry,
        &fixture->output, paused, -1, &result);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *outer = tm_answers_get(&session->libraries, result.results.items[0]);
    assert(outer && outer->bank.len == 1);
    TmAnswers *inner = tm_answers_get(&session->libraries,
        answer_bank_get(&outer->bank, 0)->result);
    assert(inner && inner->bank.len == 3);
    for (CettaIndex i = 0; i < 3; ++i)
        number(answer_bank_get(&inner->bank, i)->result, 9 - (int64_t)i);
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
    cetta_native_memory_leave(&memory);
    cetta_native_memory_release(owner);
}

static void wake_mixed_equations(Fixture *fixture) {
    CettaRuntimeSession *session = &fixture->runtime;
    Arena *output = &fixture->output;
    ask(fixture, "(bind! &wake-atoms (new-space))");
    ask(fixture, "(add-atom &wake-atoms seed)");
    Space *atoms = resolve_space(&session->registry, parse(fixture, "&wake-atoms"));
    assert(atoms);
    Atom *source = parse(fixture, "(reify (reify (chain (match &wake-atoms seed ok) $_ (amb "
        "(chain (unify (Pair (lam (ctx $f (idx 0) (idx 0))) "
        "                    (lam (ctx $g (Pair (idx 0)) (idx 0))) $saved) "
        "              (Pair (lam a) (lam b) retained)) $_ $saved) sibling))))");
    Atom *amb = source->expr.elems[1]->expr.elems[1]->expr.elems[3];
    Atom *lhs = amb->expr.elems[1]->expr.elems[1]->expr.elems[1];
    Atom *f = lhs->expr.elems[1]->expr.elems[1]->expr.elems[1];
    Atom *g = lhs->expr.elems[2]->expr.elems[1]->expr.elems[1];
    assert(f->kind == ATOM_VAR && g->kind == ATOM_VAR);
    for (unsigned trial = 0; trial < 3; ++trial) {
        bool compatible = trial != 0;
        EvalOutcome result;
        eval_outcome_init(&result);
        cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
            output, source, -1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED &&
            !result.results.len && result.frontier);
        Atom *frontier = result.frontier;
        eval_outcome_free(&result);

        eval_outcome_init(&result);
        Atom *first = parse(fixture, compatible ?
            "(Contextual 2 (lam (lam a)))" : "(Contextual 2 (lam (lam c)))");
        assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
            &session->registry, output, frontier, f, first, -1, &result) == 1);
        if (compatible) {
            assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED &&
                !result.results.len && result.frontier);
            CettaTmettaFrontier saved;
            assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &saved));
            assert(saved.suspended == 1 && saved.collecting == 2 && saved.observed_spaces == 2);
            eval_outcome_free(&result);
            eval_outcome_init(&result);
            Atom *second = parse(fixture, "(Contextual 2 (lam (lam b)))");
            bool stale = trial == 2;
            if (stale) assert(space_admit_atom(atoms, NULL, parse(fixture, "new-atom")));
            size_t advanced = cetta_tmetta_resume_with_value(&session->libraries, &session->space,
                &session->registry, output, frontier, g, second, -1, &result);
            if (stale) {
                assert(!advanced && result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED);
                assert(!result.results.len);
                eval_outcome_free(&result);
                arena_reset(output, (ArenaMark){0});
                continue;
            }
            assert(advanced == 1);
        }
        assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
        TmAnswers *outer = tm_answers_get(&session->libraries, result.results.items[0]);
        assert(outer && outer->bank.len == 1);
        TmAnswers *inner = tm_answers_get(&session->libraries,
            answer_bank_get(&outer->bank, 0)->result);
        assert(inner && inner->bank.len == (compatible ? 2 : 1));
        assert(tm_named(answer_bank_get(&inner->bank, 0)->result, "sibling"));
        if (compatible) assert(tm_named(answer_bank_get(&inner->bank, 1)->result, "retained"));
        eval_outcome_free(&result);
        arena_reset(output, (ArenaMark){0});
    }
}

static void wake_capacity_failure(Fixture *fixture) {
    CettaRuntimeSession *session = &fixture->runtime;
    Arena *output = &fixture->output;
    define(fixture, "(= (retry-head (lam $x)) (Left $x))");
    define(fixture, "(= (retry-head (lam $y)) (Right $y))");
    Atom *syntax = parse(fixture, "(reify (retry-head (hold (lam (ctx $f (idx 0) (idx 0))))))");
    Atom *call = syntax->expr.elems[1];
    Atom *lambda = call->expr.elems[1]->expr.elems[1];
    Atom *input = lambda->expr.elems[1]->expr.elems[1];
    Atom *value = parse(fixture, "(Contextual 2 (lam (lam a)))");
    assert(input->kind == ATOM_VAR);
    CettaNativeMemory *owner = cetta_native_memory_new(UINT64_MAX);
    CettaNativeMemoryScope scope;
    assert(owner);
    cetta_native_memory_enter(&scope, owner);
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        output, syntax, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    Atom *frontier = result.frontier;
    eval_outcome_free(&result);

    eval_outcome_init(&result);
    matches_until_refusal = 2;
    assert(!cetta_tmetta_resume_with_value(&session->libraries, &session->space,
        &session->registry, output, frontier, input, value, -1, &result));
    assert(!matches_until_refusal && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &info));
    assert(info.suspended == 2 && !info.runnable);
    eval_outcome_free(&result);

    cetta_native_memory_clear_failure(owner);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
        &session->registry, output, frontier, input, value, -1, &result) == 2);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *answers = tm_answers_get(&session->libraries, result.results.items[0]);
    assert(answers && answers->bank.len == 2);
    assert(atom_eq(answer_bank_get(&answers->bank, 0)->result, parse(fixture, "(Left a)")));
    assert(atom_eq(answer_bank_get(&answers->bank, 1)->result, parse(fixture, "(Right a)")));
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});
    cetta_native_memory_leave(&scope);
    cetta_native_memory_release(owner);
}

static void stale_collector_cannot_wake_writer(Fixture *fixture) {
    ask(fixture, "(bind! &wake-effect (new-space))");
    ask(fixture, "(add-atom &wake-effect coin)");
    CettaRuntimeSession *session = &fixture->runtime;
    Space *atoms = resolve_space(&session->registry, parse(fixture, "&wake-atoms"));
    Space *effects = resolve_space(&session->registry, parse(fixture, "&wake-effect"));
    assert(atoms && effects);
    Atom *source = parse(fixture,
        "(amb (if $permit (remove-atom &wake-effect coin) held) "
        "(reify (match &wake-atoms seed seen)))");
    Atom *permit = source->expr.elems[1]->expr.elems[1];
    EvalOutcome result;
    eval_outcome_init(&result);
    answers_refused = false;
    refuse_answers = true;
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        &fixture->output, source, -1, &result);
    refuse_answers = false;
    assert(answers_refused && result.completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(!result.results.len && result.frontier);
    Atom *frontier = result.frontier;
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &info));
    assert(info.collecting == 1 && info.observed_spaces == 1 && info.suspended == 1);
    eval_outcome_free(&result);

    assert(space_admit_atom(atoms, NULL, parse(fixture, "later-write")));
    SpaceReadToken version = space_read_token(effects);
    eval_outcome_init(&result);
    assert(!cetta_tmetta_resume_with_value(&session->libraries, &session->space,
        &session->registry, &fixture->output, frontier, permit,
        atom_bool(&fixture->source, true), -1, &result));
    assert(result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED && !result.results.len);
    assert(space_read_token_matches_live_space(version, effects));
    assert(space_contains_exact(effects, parse(fixture, "coin")));
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void sibling_write_stales_pending_collection(Fixture *fixture) {
    ask(fixture, "(bind! &sibling-read (new-space))");
    ask(fixture, "(add-atom &sibling-read seed)");
    CettaRuntimeSession *session = &fixture->runtime;
    Space *atoms = resolve_space(&session->registry, parse(fixture, "&sibling-read"));
    assert(atoms);
    Atom *source = parse(fixture,
        "(amb (reify (chain (match &sibling-read seed seen) $_ (if $permit yes no))) "
        " (add-atom &sibling-read sibling))");
    Atom *permit = source->expr.elems[1]->expr.elems[1]->expr.elems[3]->expr.elems[1];
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        &fixture->output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    assert(space_contains_exact(atoms, parse(fixture, "sibling")));
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(&session->libraries, result.frontier, &info));
    assert(info.collecting == 1 && info.observed_spaces == 1 && info.suspended == 1);
    Atom *frontier = result.frontier;
    eval_outcome_free(&result);

    SpaceReadToken version = space_read_token(atoms);
    eval_outcome_init(&result);
    assert(!cetta_tmetta_resume_with_value(&session->libraries, &session->space,
        &session->registry, &fixture->output, frontier, permit,
        atom_bool(&fixture->source, true), -1, &result));
    assert(result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED && !result.results.len);
    assert(space_read_token_matches_live_space(version, atoms));
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

static void sibling_collectors_resume_together(Fixture *fixture, bool contextual) {
    CettaRuntimeSession *session = &fixture->runtime;
    Atom *source = parse(fixture, contextual
        ? "(reify (amb "
          "(reify (chain (unify (lam (ctx $gate (idx 0) (idx 0))) (lam a)) $_ first)) "
          "(reify (chain (unify (lam (ctx $gate (idx 0) (idx 0))) (lam b)) $_ second))))"
        : "(reify (amb (reify (chain (run $gate) $_ first)) "
          "(reify (chain (run $gate) $_ second))))");
    Atom *producer = source->expr.elems[1]->expr.elems[1]->expr.elems[1]->expr.elems[1];
    Atom *gate = contextual
        ? producer->expr.elems[1]->expr.elems[1]->expr.elems[1] : producer->expr.elems[1];
    assert(gate->kind == ATOM_VAR);
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        &fixture->output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    CettaTmettaFrontier info;
    assert(cetta_tmetta_frontier_info(&session->libraries, result.frontier, &info));
    assert(info.collecting == 3 && info.suspended == 2);
    Atom *frontier = result.frontier;
    eval_outcome_free(&result);

    eval_outcome_init(&result);
    Atom *input = contextual
        ? parse(fixture, "(Contextual 2 (lam (lam a)))") : atom_bool(&fixture->source, true);
    assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
        &session->registry, &fixture->output, frontier, gate, input, -1, &result) == 2);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    TmAnswers *outer = tm_answers_get(&session->libraries, result.results.items[0]);
    assert(outer && outer->bank.len == 2);
    unsigned first = 0, second = 0, empty = 0;
    for (CettaIndex i = 0; i < outer->bank.len; ++i) {
        Atom *handle = answer_bank_get(&outer->bank, i)->result;
        TmAnswers *child = tm_answers_get(&session->libraries, handle);
        assert(child && child->bank.len <= 1);
        if (!child->bank.len) {
            ++empty;
            continue;
        }
        Atom *value = answer_bank_get(&child->bank, 0)->result;
        first += tm_named(value, "first");
        second += tm_named(value, "second");
    }
    assert(first == 1 && (contextual ? (second == 0 && empty == 1) : (second == 1 && empty == 0)));
    eval_outcome_free(&result);
    arena_reset(&fixture->output, (ArenaMark){0});
}

/* A held two-edge query reads both sources. While its collector is
 * pending, an unrelated edit is harmless, but removing and reinserting
 * the second edge cannot restore the old observation. */
static void suspended_join(Fixture *fixture) {
    CettaRuntimeSession *session = &fixture->runtime;
    ask(fixture, "(bind! &left-edge (new-space))");
    ask(fixture, "(bind! &right-edge (new-space))");
    ask(fixture, "(bind! &aside (new-space))");
    ask(fixture, "(add-atom &left-edge (e a b))");
    ask(fixture, "(add-atom &right-edge (e b c))");
    for (unsigned replace = 0; replace < 2; ++replace) {
        Atom *source = parse(fixture, "(reify (chain "
            "(match (| &left-edge &right-edge) (, (e a $y) (e $y $z)) $z) "
            "$v (if $gate $v no)))");
        Atom *gate = source->expr.elems[1]->expr.elems[3]->expr.elems[1];
        EvalOutcome result;
        eval_outcome_init(&result);
        cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
            &fixture->output, source, -1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
        Atom *frontier = atom_deep_copy(&fixture->retained, result.frontier);
        eval_outcome_free(&result);
        CettaTmettaFrontier info;
        assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &info));
        assert(info.observed_spaces == 2 && info.suspended == 1);
        if (replace) {
            ask(fixture, "(remove-atom &right-edge (e b c))");
            ask(fixture, "(add-atom &right-edge (e b c))");
        } else ask(fixture, "(add-atom &aside unrelated)");
        eval_outcome_init(&result);
        size_t count = cetta_tmetta_resume_with_value(&session->libraries, &session->space,
            &session->registry, &fixture->output, frontier, gate,
            atom_bool(&fixture->source, true), -1, &result);
        if (replace) {
            assert(!count && result.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED);
            assert(!result.results.len);
        } else {
            assert(count == 1 && result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
            TmAnswers *bag = tm_answers_get(&session->libraries, result.results.items[0]);
            assert(bag && bag->bank.len == 1 && tm_named(answer_bank_get(&bag->bank, 0)->result, "c"));
        }
        eval_outcome_free(&result);
        arena_reset(&fixture->output, (ArenaMark){0});
    }
}

static void wake_equation_candidates(Fixture *fixture) {
    define(fixture, "(= (delayed-head (lam a)) first)");
    define(fixture, "(= (delayed-head (lam b)) second)");
    Atom *source = parse(fixture, "(delayed-head (hold (lam (ctx $f (idx 0) (idx 0)))))");
    Atom *input = source->expr.elems[1]->expr.elems[1]->expr.elems[1]->expr.elems[1];
    assert(input->kind == ATOM_VAR);
    CettaRuntimeSession *session = &fixture->runtime;
    Arena *output = &fixture->output;
    for (unsigned i = 0; i < 2; ++i) {
        EvalOutcome result;
        eval_outcome_init(&result);
        cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
            output, source, -1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED &&
            !result.results.len && result.frontier);
        Atom *frontier = result.frontier;
        CettaTmettaFrontier info;
        assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &info));
        assert(info.suspended == 2 && !info.completed);
        eval_outcome_free(&result);
        eval_outcome_init(&result);
        Atom *given = parse(fixture, i ? "(Contextual 2 (lam (lam b)))" : "(Contextual 2 (lam (lam c)))");
        assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
            &session->registry, output, frontier, input, given, -1, &result) == 2);
        assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
        assert(atom_eq(result.results.items[0], parse(fixture, i ? "second" : "(delayed-head (lam c))")));
        eval_outcome_free(&result);
        arena_reset(output, (ArenaMark){0});
    }

    ask(fixture, "(bind! &census-effects (new-space))");
    define(fixture, "(= (delayed-with-effect $term) (add-atom &census-effects tick))");
    define(fixture, "(= (delayed-with-effect (lam a)) second)");
    source = parse(fixture, "(delayed-with-effect (hold (lam (ctx $f (idx 0) (idx 0)))))");
    input = source->expr.elems[1]->expr.elems[1]->expr.elems[1]->expr.elems[1];
    Space *effects = resolve_space(&session->registry, parse(fixture, "&census-effects"));
    assert(effects);
    EvalOutcome result;
    eval_outcome_init(&result);
    cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
        output, source, -1, &result);
    assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
    assert(space_length64(effects) == 1);
    Atom *frontier = result.frontier;
    eval_outcome_free(&result);
    eval_outcome_init(&result);
    assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space, &session->registry,
        output, frontier, input, parse(fixture, "(Contextual 2 (lam (lam c)))"), -1, &result) == 1);
    assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
    assert(atom_eq(result.results.items[0], parse(fixture, "()")));
    assert(space_length64(effects) == 1);
    eval_outcome_free(&result);
    arena_reset(output, (ArenaMark){0});

    define(fixture, "(= (staged-head (lam a) $other) (add-atom &census-effects again))");
    define(fixture, "(= (staged-head $other (lam b)) second)");
    source = parse(fixture, "(staged-head (hold (lam (ctx $f (idx 0) (idx 0)))) "
        "(hold (lam (ctx $g (idx 0) (idx 0)))))");
    Atom *first_input = source->expr.elems[1]->expr.elems[1]->expr.elems[1]->expr.elems[1];
    Atom *second_input = source->expr.elems[2]->expr.elems[1]->expr.elems[1]->expr.elems[1];
    for (unsigned i = 0; i < 2; ++i) {
        eval_outcome_init(&result);
        cetta_tmetta_eval(&session->libraries, &session->space, &session->registry,
            output, source, -1, &result);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && result.frontier);
        frontier = result.frontier;
        eval_outcome_free(&result);
        eval_outcome_init(&result);
        Atom *given = parse(fixture, i ? "(Contextual 2 (lam (lam a)))" : "(Contextual 2 (lam (lam c)))");
        assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
            &session->registry, output, frontier, first_input, given, -1, &result) == 2);
        assert(result.completion == CETTA_EVAL_INCOMPLETE_SUSPENDED && !result.results.len);
        CettaTmettaFrontier info;
        assert(cetta_tmetta_frontier_info(&session->libraries, frontier, &info));
        assert(info.suspended == 1 && info.completed == i);
        assert(space_length64(effects) == 1 + i);
        eval_outcome_free(&result);
        eval_outcome_init(&result);
        assert(cetta_tmetta_resume_with_value(&session->libraries, &session->space,
            &session->registry, output, frontier, second_input,
            parse(fixture, "(Contextual 2 (lam (lam d)))"), -1, &result) == 1);
        assert(result.completion == CETTA_EVAL_COMPLETE && result.results.len == 1);
        assert(atom_eq(result.results.items[0],
            parse(fixture, i ? "()" : "(staged-head (lam c) (lam d))")));
        assert(space_length64(effects) == 1 + i);
        eval_outcome_free(&result);
        arena_reset(output, (ArenaMark){0});
    }
}

static void fresh_runtime_inputs(Fixture *fixture) {
    Atom *source = parse(fixture, "(let $x outer (let $code &foreign-code "
        "(let $a (run $code) (let $b (run $code) (Pair $a $b)))))");
    Atom *name = source->expr.elems[1];
    Atom *payload = atom_expr2(&fixture->source, atom_symbol(&fixture->source, "hold"), name);
    assert(payload);
    registry_bind_id(&fixture->runtime.registry, symbol_intern_cstr(g_symbols, "&foreign-code"), payload);
    Atom *result = ask_atom(fixture, source);
    assert(result->kind == ATOM_EXPR && result->expr.len == 3);
    const Atom *a = result->expr.elems[1], *b = result->expr.elems[2];
    assert(a->kind == ATOM_VAR && b->kind == ATOM_VAR);
    assert(!var_id_eq(a->var_id, b->var_id));
    assert(!cetta_frame_identity_is_none(a->var_id.epoch) &&
        !cetta_frame_identity_is_none(b->var_id.epoch));
}

/* Run the checks in a session of their own. */
static void in_session(CettaLanguageId language, const char *program, void (*checks)(Fixture *)) {
    CettaNameDomain names;
    cetta_name_domain_init(&names);
    CettaNameContext previous = cetta_name_context_current();
    CettaNameContext name_context = cetta_name_domain_context(&names);
    cetta_name_context_install(&name_context);
    Fixture *fixture = calloc(1, sizeof *fixture);
    assert(fixture);
    arena_init_detached(&fixture->source); arena_init_detached(&fixture->output); arena_init_detached(&fixture->retained);
    assert(cetta_runtime_session_init(&fixture->runtime, &fixture->source, language, NULL));
    assert(cetta_runtime_session_open_root(&fixture->runtime, &fixture->source));
    CettaLibraryContext *previous_library = eval_exchange_library_context(&fixture->runtime.libraries);
    CettaEvalResources *resources = eval_resources_exchange(fixture->runtime.resources);
    CettaEvalGc *collector = eval_collector_exchange(eval_resources_collector(fixture->runtime.resources));
    cetta_library_context_set_exec_path(&fixture->runtime.libraries, program);
    checks(fixture);
    arena_free(&fixture->output); arena_free(&fixture->retained);
    cetta_runtime_session_dispose(&fixture->runtime);
    arena_free(&fixture->source);
    eval_collector_exchange(collector); eval_resources_exchange(resources);
    eval_exchange_library_context(previous_library);
    free(fixture);
    cetta_name_context_install(&previous);
    cetta_name_domain_free(&names);
}

static void tmetta_checks(Fixture *fixture) {
    define(fixture, "(= (identity $x) $x)");
    number(ask(fixture, "(identity 7)"), 7);
    publication(fixture);
    ordered_publication(fixture);
    linked_space(fixture);
    escaped_answers(fixture);
    counted_query_captures(fixture);
    compiled_sharing(fixture);
    shared_dag(fixture);
    retained_frontiers(fixture);
    ordered_answers(fixture);
    canonical_residuals(fixture);
    wake_inputs(fixture);
    publication_failure(fixture, false);
    publication_failure(fixture, true);
    capture_publication_failure(fixture);
    capture_read_revalidation(fixture);
    stored_frame_words(fixture);
    collection_publication_failure(fixture);
    wake_guard(fixture);
    observed_space_revision(fixture);
    retained_code_binder(fixture);
    match_capacity_failure(fixture);
    retry_unpublished_read(fixture);
    wake_mixed_equations(fixture);
    wake_capacity_failure(fixture);
    stale_collector_cannot_wake_writer(fixture);
    sibling_write_stales_pending_collection(fixture);
    sibling_collectors_resume_together(fixture, false);
    sibling_collectors_resume_together(fixture, true);
    suspended_join(fixture);
    wake_equation_candidates(fixture);
    fresh_runtime_inputs(fixture);
}

int main(int argc, char **argv) {
    (void)argc;
    in_session(CETTA_LANGUAGE_HE, argv[0], he_scan);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], bounded_reads);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], retry_stream);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], retry_join);
    in_session(CETTA_LANGUAGE_TMETTA, argv[0], retry_join);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], choose_suffix);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], pinned_read_edit);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], joined_read);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], join_admission_changes);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], retained_imports);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], checked_extensions);
    in_session(CETTA_LANGUAGE_TMETTA, argv[0], bounded_reads);
    in_session(CETTA_LANGUAGE_TMETTA, argv[0], tmetta_checks);
    in_session(CETTA_LANGUAGE_RELAY, argv[0], paused_beside_linked_space);
    puts("PASS: tmetta full answers, escaped thunks, resumable frontiers, shared DAGs and atomic publication");
    return 0;
}
