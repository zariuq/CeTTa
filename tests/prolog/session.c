#define _POSIX_C_SOURCE 200809L
#include "native/prolog/internal.h"
#include "native/prolog/atoms.h"
#include "native/prolog/continuation.h"
#include "native/prolog/collection_pages.h"
#include "term_unify.h"
#include "term_canon.h"
#include "match_decision.h"
#include "term_domain.h"
#include "native_memory.h"
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <unistd.h>

/* Fail one real growth request, without imposing a limit on the host. */
static bool fail_block, fail_vector;
static size_t refuse_at;
static bool refuse_growth(void) {
    return refuse_at && !--refuse_at;
}
/* Or fail the n-th malloc or realloc, wherever it is made. */
static size_t refuse_allocation_at;
static bool refuse_allocation(void) {
    return refuse_allocation_at && !--refuse_allocation_at;
}
void *__real_malloc(size_t);
void *__wrap_malloc(size_t size) {
    return refuse_allocation() ? NULL : __real_malloc(size);
}
bool __real_arena_try_reserve(Arena *, size_t);
void *__real_realloc(void *, size_t);
bool __wrap_arena_try_reserve(Arena *pool, size_t size) {
    if (fail_block || refuse_growth()) {
        fail_block = false;
        return false;
    }
    return __real_arena_try_reserve(pool, size);
}
void *__wrap_realloc(void *ptr, size_t size) {
    if (fail_vector || refuse_growth() || refuse_allocation()) {
        fail_vector = false;
        return NULL;
    }
    return __real_realloc(ptr, size);
}

/* A refused unification or graph match must never cause a replay. */
static bool refuse_match, refuse_unifier;
CettaUnifyStatus __real_cetta_unify_compounds(SearchContext *, Atom *, Atom *,
                                              const CettaUnifyPolicy *);
CettaUnifyStatus __wrap_cetta_unify_compounds(SearchContext *ctx, Atom *a, Atom *b,
                                              const CettaUnifyPolicy *policy) {
    if (refuse_unifier) {
        refuse_unifier = false;
        return CETTA_UNIFY_CAPACITY;
    }
    return __real_cetta_unify_compounds(ctx, a, b, policy);
}
CettaTermMatchStatus __real_term_graph_match_compounds(Arena *, const CettaTermMatchPair *, size_t,
                                                       CettaTermMatchMode, CettaTermConstructors,
                                                       bool (*)(Atom *, Atom *), CettaTermMatch *);
CettaTermMatchStatus
__wrap_term_graph_match_compounds(Arena *arena, const CettaTermMatchPair *pairs, size_t count,
                                  CettaTermMatchMode mode, CettaTermConstructors syntax,
                                  bool (*eq)(Atom *, Atom *), CettaTermMatch *out) {
    if (refuse_match) {
        refuse_match = false;
        return CETTA_TERM_MATCH_NO_MEMORY;
    }
    return __real_term_graph_match_compounds(arena, pairs, count, mode, syntax, eq, out);
}

static void check_resume(PlSession *p) {
    assert(cetta_prolog_query(p, "path(a,Y).") == 0);
    assert(cetta_prolog_next(p, 0) == PL_PENDING);
    unsigned answers = 0, pauses = 0;
    for (;;) {
        PlStatus status = cetta_prolog_next(p, 1);
        if (status == PL_DONE)
            break;
        if (status == PL_ANSWER)
            answers++;
        else {
            assert(status == PL_PENDING);
            pauses++;
        }
        assert(answers + pauses < 1000);
    }
    assert(answers == 3 && pauses > 0);
    cetta_prolog_close(p);
    /* Suspend while generating, collecting and trying the next group. */
    assert(!cetta_prolog_query(p, "bagof(Y,edge(X,Y),L),findall(V,edge(X,V),L)."));
    answers = 0;
    for (unsigned step = 0;; step++) {
        assert(step < 500);
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        assert(state == PL_ANSWER || state == PL_PENDING);
        answers += state == PL_ANSWER;
    }
    assert(answers == 2);
    cetta_prolog_close(p);
    assert(!cetta_prolog_query(p, "bagof(Y,edge(X,Y),_)."));
    assert(cetta_prolog_next(p, 2) == PL_PENDING);
    cetta_prolog_close(p);
    assert(cetta_prolog_query(p, "loop.") == 0);
    assert(cetta_prolog_next(p, 11) == PL_PENDING);
    assert(cetta_prolog_next(p, 41) == PL_PENDING);
    cetta_prolog_close(p);
    assert(cetta_prolog_query(p, "assertz(item(1)), ((true;true), fail ; true).") == 0);
    while (cetta_prolog_next(p, 1) == PL_PENDING) {
    }
    cetta_prolog_close(p);
    assert(cetta_prolog_query(p, "findall(X,item(X),[1]).") == 0);
    assert(cetta_prolog_next(p, 100) == PL_ANSWER);
    cetta_prolog_close(p);
}
static void one_answer(PlSession *p, const char *goal) {
    assert(cetta_prolog_query(p, goal) == 0);
    PlStatus status;
    do {
        status = cetta_prolog_next(p, 31);
    } while (status == PL_PENDING);
    assert(status == PL_ANSWER);
    cetta_prolog_close(p);
}

static void check_constructor_resume(void) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && !cetta_prolog_load(p, NULL,
        "append([],Ys,Ys). append([X|Xs],Ys,[X|Tail]):-append(Xs,Ys,Tail). "
        "descend(T,R):-functor(T,F,N),T=..[G|Xs],compare(=,F,G),arg(N,T,Last),"
        "append(Xs,[Last],Ys),R=result(F,Ys). "
        "attempt(Q):- (Q=f(a,b);Q=g(c,d))."));
    for (int64_t fuel = 1; fuel <= 24; ++fuel) {
        assert(!cetta_prolog_query(p,
            "attempt(Q),descend(Q,A),"
            "(Q==f(a,b)->A==result(f,[a,b,b]);A==result(g,[c,d,d]))."));
        unsigned answers = 0;
        for (;;) {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            PlStatus status = cetta_prolog_next(p, fuel);
            if (status == PL_DONE)
                break;
            assert(status == PL_PENDING || status == PL_ANSWER);
            answers += status == PL_ANSWER;
        }
        assert(answers == 2);
        cetta_prolog_close(p);
    }
    cetta_prolog_free(p);
}
static void check_limited_resume(void) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !cetta_prolog_load(p, NULL,
        "loop :- loop. count(0) :- !. count(N) :- M is N-1,count(M)."));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    for (int64_t fuel = 1; fuel <= 12; ++fuel) {
        assert(!cetta_prolog_query(p,
            "findall(X-R,(call_with_inference_limit((between(1,2,X),garbage_collect),40,R),"
            "count(50)),[1-true,2-!]),"
            "call_with_depth_limit((garbage_collect,loop),50,depth_limit_exceeded),"
            "call_with_depth_limit((count(4),count(2)),8,6),"
            "call_with_inference_limit((garbage_collect,loop),80,inference_limit_exceeded),"
            "call_with_inference_limit(count(4),5,!)."));
        PlStatus state;
        do {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            state = cetta_prolog_next(p, fuel);
            if (state == PL_PENDING) {
                CettaOwnedContinuation held = {0};
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
            }
        } while (state == PL_PENDING);
        assert(state == PL_ANSWER);
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
    }
    assert(!cetta_prolog_query(p, "call_with_depth_limit(loop,10000,_)."));
    assert(cetta_prolog_next(p, 20) == PL_PENDING);
    cetta_prolog_close(p);
    one_answer(p, "count(4).");
    assert(!cetta_prolog_query(p, "call_with_depth_limit(throw(error_in_search),10,_)."));
    assert(cetta_prolog_next(p, -1) == PL_EXCEPTION);
    cetta_prolog_close(p);
    one_answer(p, "count(4).");
    cetta_prolog_free(p);
}
static void check_tabled_resume(void) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !cetta_prolog_load(p, NULL,
        ":- table reach/2. "
        "reach(S,T):-reach(S,V),edge(V,T). reach(S,T):-edge(S,T). "
        "edge(a,b). edge(a,b). edge(b,c). edge(c,a)."));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    /* Stop at different points in production. Closing a partial call
     * must never make that prefix the complete result of the next one. */
    for (unsigned stop = 1; stop <= 20; ++stop) {
        one_answer(p, "abolish_all_tables.");
        assert(!cetta_prolog_query(p, "reach(a,X)."));
        PlStatus state = cetta_prolog_next(p, stop);
        assert(state == PL_PENDING || state == PL_ANSWER);
        cetta_prolog_close(p);
        assert(!cetta_prolog_query(p, "reach(a,Y)."));
        unsigned answers = 0;
        do {
            state = cetta_prolog_next(p, 1);
            if (state == PL_PENDING) {
                CettaOwnedContinuation held = {0};
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                assert(cetta_prolog_next(p, -1) == PL_PENDING);
                assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
            } else if (state == PL_ANSWER)
                ++answers;
        } while (state == PL_PENDING || state == PL_ANSWER);
        assert(state == PL_DONE && answers == 3);
        cetta_prolog_close(p);
    }
    one_answer(p, "abolish_all_tables, G=reach(a,_), call(G).");
    assert(!cetta_prolog_load(p, NULL,
        ":- table best(_,lattice(smaller/3)). "
        "best(x,4). best(y,2). best(x,1). smaller(A,B,C):-C is min(A,B). "
        ":- table suspect/2. suspect(_,partial). suspect(_,_):-throw(retry)."));
    for (unsigned stop = 1; stop <= 24; ++stop) {
        one_answer(p, "abolish_all_tables.");
        assert(!cetta_prolog_query(p, "best(K,N)."));
        PlStatus state = cetta_prolog_next(p, stop);
        assert(state == PL_ANSWER || state == PL_PENDING);
        cetta_prolog_close(p);
        one_answer(p, "findall(K-N,best(K,N),L),msort(L,[x-1,y-2]).");
    }
    /* A failed producer must not leave a growing answer prefix behind.
     * A completed sibling is still observable after each cancellation. */
    size_t early = 0, late = 0;
    for (unsigned i = 0; i < 2048; ++i) {
        assert(!cetta_prolog_query(p, "catch(suspect(x,_),retry,true),best(x,N),N=1."));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        CettaOwnedContinuation held = {0};
        CettaContinuationStorage bytes = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_owned_continuation_storage(&held, &bytes));
        size_t used = bytes.shared_bytes + bytes.exclusive_bytes;
        size_t *peak = i < 256 ? &early : &late;
        if (used > *peak)
            *peak = used;
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        cetta_prolog_close(p);
    }
    assert(early && late < 2 * early);
    one_answer(p, "findall(K-N,best(K,N),L),msort(L,[x-1,y-2]).");
    cetta_prolog_free(p);
}

static void check_concurrent_resume(void) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !pl_swi_libraries(p, ".") && !cetta_prolog_load(p, NULL,
        ":- use_module(library(thread)). :- dynamic seen/1. "
        "gen(a). gen(b). spin:-spin. "
        "task(a):-setup_call_cleanup(assertz(seen(start)),spin,assertz(seen(stop))). "
        "task(b)."));
    CettaContinuationMachine m = cetta_prolog_machine(p);
    for (unsigned stop = 0; stop < 2; ++stop) {
        assert(!cetta_prolog_query(p, "once(concurrent_and(gen(X),task(X),[threads(2)])),X=b."));
        PlStatus state = PL_PENDING;
        for (unsigned i = 0; i < 5000 && state == PL_PENDING; ++i) {
            state = cetta_prolog_next(p, 1);
            if (state != PL_PENDING)
                break;
            CettaOwnedContinuation held = {0};
            assert(cetta_continuation_capture(m, &held) == CETTA_CONTINUATION_READY);
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            if (stop && i == 100) {
                cetta_owned_continuation_destroy(&held);
                break;
            }
            assert(cetta_continuation_restore(m, &held) == CETTA_CONTINUATION_READY);
        }
        assert(state == (stop ? PL_PENDING : PL_ANSWER));
        cetta_prolog_close(p);
        one_answer(p, "findall(K,seen(K),[start,stop]),retractall(seen(_)).");
    }
    /* A callback's private catcher cannot spend the caller's credit
     * again. The caller cancels all workers, running their cleanups. */
    one_answer(p, "call_with_inference_limit("
                  "concurrent_and(true,catch(task(a),_,assertz(seen(wrong))),[threads(2)]),"
                  "2000,inference_limit_exceeded),findall(K,seen(K),[start,stop]).");
    one_answer(p, "call_with_inference_limit("
                  "concurrent_and(true,call_with_inference_limit(spin,20,S),[threads(2)]),"
                  "2000,_),S==inference_limit_exceeded.");
    /* An interrupted worker cannot perform the effect after its wait. */
    one_answer(p, "catch(call_with_time_limit(0.02,"
                  "concurrent_and(true,(sleep(0.2),assertz(seen(late))),[threads(2)]),scope),"
                  "E,true),E==time_limit_exceeded(scope),\\+seen(late).");
    cetta_prolog_free(p);
}

/* A host may stop between fetching an engine request and yielding its
 * answer. The engine is retained by name. A later caller must receive
 * only its own reply, even after the host drops a continuation. */
static void check_engine_pulls(void) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !pl_swi_libraries(p, ".") && !cetta_prolog_load(p, NULL,
        ":- dynamic visited/1. "
        "service :- engine_fetch(X), garbage_collect, assertz(visited(X)), "
        "           engine_yield(reply(X)), service."));
    CettaContinuationMachine m = cetta_prolog_machine(p);
    unsigned stop = 0;
    for (;; ++stop) {
        assert(stop < 100);
        one_answer(p, "engine_create(_,service,server).");
        assert(!cetta_prolog_query(p, "engine_post(server,first,reply(first))."));
        PlStatus status = cetta_prolog_next(p, stop);
        if (status == PL_PENDING) {
            CettaOwnedContinuation held = {0};
            assert(cetta_continuation_capture(m, &held) == CETTA_CONTINUATION_READY);
            cetta_owned_continuation_destroy(&held);
        } else {
            assert(status == PL_ANSWER);
            cetta_prolog_close(p);
        }
        one_answer(p, "garbage_collect,engine_post(server,second,reply(second)),"
                      "engine_destroy(server).");
        one_answer(p, status == PL_ANSWER ?
                 "findall(X,visited(X),[first,second]),retractall(visited(_))." :
                 "findall(X,visited(X),L),(L==[second];L==[first,second]),retractall(visited(_)).");
        if (status == PL_ANSWER)
            break;
    }
    assert(stop > 2);
    cetta_prolog_free(p);
    printf("PASS: dropped engine pulls at %u boundaries, tagged replies on resume\n", stop);
}

/* A value, its delayed goals and its proof premises share a renaming.
 * The embedding must be able to inspect them after advancing the cursor. */
static void check_exported_cycle(Arena *pool, PlAnswerParts parts, bool open) {
    CettaTermConstructors lists = {atom_symbol_register_id(atom_symbol(pool, "[]")),
                                    atom_symbol_register_id(atom_symbol(pool, "[|]")), true};
    assert(parts.value && !!parts.goals == open && !!parts.condition == open);
    Atom *ring = term_graph_open_compound(pool, parts.value, lists);
    assert(ring && ring->kind == ATOM_EXPR && ring->expr.len == 3);
    assert(atom_is_symbol(ring->expr.elems[0], "ring"));
    assert(atom_is_rational_value(ring->expr.elems[1]));
    Atom *again = term_graph_open_compound(pool, ring->expr.elems[1], lists);
    Atom *v = ring->expr.elems[2];
    assert(v->kind == ATOM_VAR && atom_eq(v, again->expr.elems[2]));
    if (!open)
        return;
    Atom *goals = term_graph_open_compound(pool, parts.goals, lists);
    assert(goals->kind == ATOM_EXPR && atom_is_symbol(goals->expr.elems[0], "[|]"));
    Atom *dif = term_graph_open_compound(pool, goals->expr.elems[1], lists);
    assert(atom_is_symbol(dif->expr.elems[0], "dif") && atom_eq(v, dif->expr.elems[1]));
    assert(atom_is_symbol(dif->expr.elems[2], "ban"));
    Atom *named = term_graph_open_compound(pool, parts.condition, lists);
    assert(named->kind == ATOM_EXPR && atom_is_symbol(named->expr.elems[0], ":"));
    Atom *premise = term_graph_open_compound(pool, named->expr.elems[2], lists);
    assert(atom_is_symbol(premise->expr.elems[0], "open_row") && atom_eq(v, premise->expr.elems[1]));
}

/* Refusing an observation must not consume the yield or leak the owner's
 * symbol table. The recipient can retry in its original domain. */
static void check_cycle_readouts(PlSession *p, Atom *goal, Atom *projection, bool open) {
    assert(cetta_prolog_query_atoms(p, goal, projection));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    const SymbolTable *names = g_symbols;
    CettaNativeMemory *prior = cetta_native_memory_current();
    Arena retained;
    arena_init_detached(&retained);
    assert(atom_symbol(&retained, "different_first_symbol"));
    PlAnswerParts saved;
    PlProjectionStatus expected = open ? PL_PROJECTION_OPEN : PL_PROJECTION_PLAIN;
    assert(cetta_prolog_answer_parts(p, &retained, &saved) == expected);
    check_exported_cycle(&retained, saved, open);
    size_t failures = 0;
    for (unsigned mode = 0; mode < 2; ++mode) {
        size_t *refuse = mode ? &refuse_at : &refuse_allocation_at;
        size_t rejected = 0;
        for (size_t n = 1;; ++n) {
            Arena a;
            arena_init_detached(&a);
            PlAnswerParts output = saved;
            *refuse = n;
            PlProjectionStatus status = cetta_prolog_answer_parts(p, &a, &output);
            bool fired = !*refuse;
            *refuse = 0;
            assert(g_symbols == names && cetta_native_memory_current() == prior);
            if (status == PL_PROJECTION_FAILED) {
                assert(fired && !output.value && !output.goals && !output.condition);
                ++rejected;
                assert(cetta_prolog_answer_parts(p, &a, &output) == expected);
            } else {
                assert(status == expected);
            }
            check_exported_cycle(&a, output, open);
            arena_free(&a);
            if (!fired)
                break;
        }
        assert(rejected);
        failures += rejected;
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    check_exported_cycle(&retained, saved, open);
    arena_free(&retained);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: cyclic %s answer in another symbol table, %zu refused exports\n",
           open ? "conditional" : "plain", failures);
}

/* A value need not reach all the variables of the proof. Supplying
 * the whole proof must not execute a suspended action. */
static void check_private_goals(PlSession *p, Arena *a) {
    assert(!cetta_prolog_load(p, NULL,
        ":- dynamic touched/0. "
        "waiting :- freeze(_,assertz(touched)),garbage_collect,true. "
        "pending :- waiting,undefined. "
        "again :- freeze(X,true),(X=ready;true),garbage_collect,true. "
        "again. "));
    Atom *ok = atom_symbol(a, "ok"), *value = ok;
    PlAnswerParts parts;
    assert(cetta_prolog_query_atoms(p, atom_symbol(a, "pending"), ok));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_answer_plain(p, a, &value) == PL_PROJECTION_OPEN && !value);
    assert(cetta_prolog_answer_parts(p, a, &parts) == PL_PROJECTION_OPEN);
    assert(parts.condition && parts.goals && atom_is_symbol(parts.value, "ok"));
    cetta_prolog_close(p);
    Atom *freeze = parts.goals->expr.elems[1];
    assert(atom_is_symbol(freeze->expr.elems[0], "freeze"));
    assert(freeze->expr.elems[1]->kind == ATOM_VAR);
    one_answer(p, "\\+ touched.");

    for (int64_t fuel = 1; fuel <= 9; ++fuel) {
        assert(cetta_prolog_query_atoms(p, atom_symbol(a, "again"), ok));
        unsigned rows = 0;
        for (;;) {
            PlStatus next = cetta_prolog_next(p, fuel);
            if (next == PL_PENDING)
                continue;
            if (next == PL_DONE)
                break;
            assert(next == PL_ANSWER && rows < 3);
            bool open = rows++ == 1;
            PlProjectionStatus expected = open ? PL_PROJECTION_OPEN : PL_PROJECTION_PLAIN;
            assert(cetta_prolog_answer_plain(p, a, &value) == expected);
            assert(open ? !value : atom_is_symbol(value, "ok"));
            assert(cetta_prolog_answer_parts(p, a, &parts) == expected);
            assert(!parts.condition && !!parts.goals == open);
        }
        assert(rows == 3);
        cetta_prolog_close(p);
    }

    /* A previous query's global, a failed alternative and the inside
     * of an ordinary SWI collection are outside this proof. */
    one_answer(p, "dif(Y,ban),nb_setval(saved_condition,Y).");
    const char *closed[] = {"true.", "garbage_collect,true.", "(waiting,fail;true).",
                            "findall(ok,waiting,[ok]),garbage_collect,true.",
                            "freeze(X,true),X=ready,garbage_collect,true."};
    for (size_t i = 0; i < sizeof(closed) / sizeof(*closed); ++i) {
        assert(!cetta_prolog_query(p, closed[i]));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(cetta_prolog_answer_plain(p, a, &value) == PL_PROJECTION_PLAIN && value);
        cetta_prolog_close(p);
    }
    const char *open[] = {"waiting.", "when(nonvar(_),fail),garbage_collect,true.",
                          "nb_getval(saved_condition,Y),garbage_collect,true."};
    for (size_t i = 0; i < sizeof(open) / sizeof(*open); ++i) {
        assert(!cetta_prolog_query(p, open[i]));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(cetta_prolog_answer_plain(p, a, &value) == PL_PROJECTION_OPEN && !value);
        assert(cetta_prolog_answer_parts(p, a, &parts) == PL_PROJECTION_OPEN);
        assert(!parts.condition && parts.goals);
        cetta_prolog_close(p);
    }
    one_answer(p, "nb_delete(saved_condition),\\+ touched.");
    puts("PASS: private proof obligations survive collection and retry in nine budgets");
}

static void check_answer_parts(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !pl_swi_libraries(p, ".") && !cetta_prolog_load(p, NULL,
        ":- use_module(library(wfs)). :- table open_row/1. "
        "open_row(X) :- tnot(open_row(X)). "
        "circle(X) :- X=ring(X,Y),dif(Y,ban),open_row(Y),garbage_collect. "
        "unrestricted(X) :- X=ring(X,_),garbage_collect. "
        "restricted(X) :- open_row(X),dif(X,ban). restricted(clear)."));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    Atom *pair = atom_expr3(&a, atom_symbol(&a, "pair"), x, x);
    Atom *goal = atom_expr2(&a, atom_symbol(&a, "restricted"), x);
    PlAnswerParts open, plain;
    Atom *value = x;
    assert(cetta_prolog_answer_plain(p, &a, &value) == PL_PROJECTION_FAILED && !value);
    assert(cetta_prolog_answer_parts(p, &a, &open) == PL_PROJECTION_FAILED);
    assert(cetta_prolog_query_atoms(p, goal, pair));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(!cetta_prolog_answer_atom(p, &a));
    assert(cetta_prolog_answer_plain(p, &a, &value) == PL_PROJECTION_OPEN && !value);
    assert(cetta_prolog_answer_parts(p, &a, &open) == PL_PROJECTION_OPEN);
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_answer_parts(p, &a, &plain) == PL_PROJECTION_PLAIN);
    assert(plain.value && !plain.condition && !plain.goals);
    assert(atom_is_symbol(plain.value->expr.elems[1], "clear"));
    assert(cetta_prolog_answer_plain(p, &a, &value) == PL_PROJECTION_PLAIN && value);
    assert(atom_eq(plain.value, cetta_prolog_answer_atom(p, &a)));
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    assert(open.value && open.goals && open.condition);
    Atom *v = open.value->expr.elems[1], *dif = open.goals->expr.elems[1];
    assert(v->kind == ATOM_VAR && atom_eq(v, open.value->expr.elems[2]));
    assert(atom_is_symbol(dif->expr.elems[0], "dif") && atom_eq(v, dif->expr.elems[1]));
    assert(atom_is_symbol(dif->expr.elems[2], "ban"));
    Atom *premise = open.condition->expr.elems[2];
    assert(atom_is_symbol(premise->expr.elems[0], "open_row") && atom_eq(v, premise->expr.elems[1]));
    check_cycle_readouts(p, atom_expr2(&a, atom_symbol(&a, "circle"), x), x, true);
    check_cycle_readouts(p, atom_expr2(&a, atom_symbol(&a, "unrestricted"), x), x, false);
    /* A ground payload can have an open proof with no delayed variable. */
    assert(cetta_prolog_query_atoms(p, atom_symbol(&a, "undefined"), atom_symbol(&a, "ok")));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_answer_parts(p, &a, &open) == PL_PROJECTION_OPEN);
    assert(atom_is_symbol(open.value, "ok") && !open.goals && open.condition);
    assert(cetta_prolog_answer_plain(p, &a, &value) == PL_PROJECTION_OPEN && !value);
    assert(!cetta_prolog_answer_atom(p, &a));
    cetta_prolog_close(p);
    check_private_goals(p, &a);
    /* The named text form uses the same variable in the equation and goal. */
    assert(!cetta_prolog_query(p, "dif(X,ban)."));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_answer_parts(p, &a, &open) == PL_PROJECTION_OPEN);
    assert(open.goals && !open.condition && !cetta_prolog_answer_atom(p, &a));
    cetta_prolog_free(p);
    Atom *equation = open.value->expr.elems[1];
    assert(atom_is_symbol(equation->expr.elems[1], "X"));
    assert(atom_eq(equation->expr.elems[2], open.goals->expr.elems[1]->expr.elems[1]));
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: structured and named answers retain joint conditions after close");
}

static void check_memory(PlSession *p) {
    /* The failing transition spends one unit of fuel. Its handler must
     * still be pending, with changes made before the catch intact. */
    for (unsigned i = 0; i < 2; i++) {
        assert(!cetta_prolog_query(p, "catch((functor(T,f,256),findall(T,repeat,_)),"
                                      "error(resource_error(memory),_),true)."));
        assert(cetta_prolog_next(p, 1) == PL_PENDING);
        /* The computation can do without the growth of an auxiliary table.
         * Refuse until it asks for something that it needs. */
        PlStatus state = PL_PENDING;
        for (unsigned refused = 0; state == PL_PENDING; refused++) {
            assert(refused < 100);
            fail_block = i == 0;
            fail_vector = i != 0;
            for (unsigned step = 0; fail_block || fail_vector; step++) {
                assert(step < 5000);
                assert(cetta_prolog_next(p, 1) == PL_PENDING);
            }
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            state = cetta_prolog_next(p, 20);
        }
        assert(state == PL_ANSWER);
        assert(cetta_prolog_next(p, 20) == PL_DONE);
        cetta_prolog_close(p);
        one_answer(p, "findall(X,edge(a,X),[b,d]).");
    }
    assert(!cetta_prolog_query(p, "functor(_,huge,65535)."));
    fail_block = true;
    assert(cetta_prolog_next(p, 10) == PL_EXCEPTION && !fail_block);
    assert(cetta_prolog_next(p, 10) == PL_EXCEPTION);
    cetta_prolog_close(p);
    one_answer(p, "functor(T,pair,2),T=pair(a,b).");
}

/* Refuse each successive growth up to the first uninterrupted run.
 * Drive updates past a clause-store rebuild and retry a bag with duplicates.
 * A handler answer is distinguishable from ordinary exhaustion. Where the
 * search can do without what is refused, it goes on. */
static size_t check_growth_recovery(const char *query) {
    size_t raised = 0;
    for (size_t request = 1;; ++request) {
        PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(
            p &&
            !cetta_prolog_load(
                p, NULL,
                ":- dynamic(k/1). k(kept). "
                "walk(0):-!. walk(N):-assertz(k(f(N))),retract(k(f(N))),M is N-1,walk(M). "
                "bag(0):-!. bag(N):-findall(A,(A=f(N);A=f(a);A=f(a)),[_,_,_]),M is N-1,bag(M)."));
        assert(!cetta_prolog_query(p, query));
        refuse_at = request;
        PlStatus state = cetta_prolog_next(p, -1);
        bool refused = !refuse_at;
        refuse_at = 0;
        assert(state == PL_DONE || (refused && state == PL_ANSWER));
        raised += state == PL_ANSWER;
        cetta_prolog_close(p);
        one_answer(p, "current_prolog_flag(char_conversion,on),"
                      "findall(t,k(kept),[t]),asserta(k(yes)),retract(k(yes)).");
        cetta_prolog_free(p);
        if (!refused) {
            assert(raised);
            return request - 1;
        }
    }
}

static void check_components(PlSession *p) {
    assert(
        !cetta_prolog_load(p, NULL,
                           ":- dynamic([arc/2,step/2,aux/0]). "
                           "arc(a,b). arc(a,b). arc(b,c). "
                           "step(X,Y):-arc(X,Y). step(X):-arc(X,_),!. "
                           "route(X,Y):-step(X,Y). route(X,Z):-step(X,Y),route(Y,Z). "
                           "odd(X,Y):-even(X,Y). even(X,Y):-odd(X,Y). even(X,Y):-arc(X,Y). "
                           "wait(X):-missing(X). lifted(X):-call(arc,X,_). "
                           "broad(X):-arc(X,f(_)). builtin(X):-arc(X,_),ground(X). "
                           "churn(0):-!. churn(N):-assertz(aux),retract(aux),M is N-1,churn(M)."));
    assert(cetta_prolog_datalog_fragment(p, "route", 2));
    assert(cetta_prolog_datalog_fragment(p, "odd", 2));
    assert(!cetta_prolog_datalog_fragment(p, "step", 1));
    assert(!cetta_prolog_datalog_fragment(p, "lifted", 1));
    assert(!cetta_prolog_datalog_fragment(p, "broad", 1));
    assert(!cetta_prolog_datalog_fragment(p, "builtin", 1));
    assert(!cetta_prolog_datalog_fragment(p, "wait", 1));
    one_answer(p, "assertz(missing(k)),retractall(missing(_)).");
    assert(cetta_prolog_datalog_fragment(p, "wait", 1));
    one_answer(p, "abolish(missing/1).");
    assert(!cetta_prolog_datalog_fragment(p, "wait", 1));

    /* The open arc/2 call retains its generation. A fresh inspection
     * observes the cut immediately, including through the recursive cycle. */
    assert(!cetta_prolog_query(p, "arc(a,_),assertz((arc(a,z):- !))."));
    assert(cetta_prolog_next(p, 1) == PL_PENDING);
    assert(cetta_prolog_datalog_fragment(p, "route", 2));
    for (unsigned i = 0; i < 2; i++) {
        assert(cetta_prolog_next(p, 32) == PL_ANSWER);
        assert(!cetta_prolog_datalog_fragment(p, "odd", 2));
        assert(!cetta_prolog_datalog_fragment(p, "route", 2));
        assert(cetta_prolog_datalog_fragment(p, "path", 2));
    }
    assert(cetta_prolog_next(p, 32) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "retract((arc(a,z):- !)).");
    assert(!cetta_prolog_datalog_fragment(p, "route", 2));
    one_answer(p, "retract((arc(a,z):- !)),asserta(arc(f(a),z)).");
    assert(!cetta_prolog_datalog_fragment(p, "route", 2));
    one_answer(p, "retract(arc(f(a),z)),churn(320).");
    assert(cetta_prolog_datalog_fragment(p, "route", 2));
    assert(cetta_prolog_datalog_fragment(p, "even", 2));
    one_answer(p, "findall(Y,route(a,Y),[b,b,c,c]).");
    one_answer(p, "assertz((step(X,T):-arc(X,_))).");
    assert(!cetta_prolog_datalog_fragment(p, "route", 2));
    assert(cetta_prolog_datalog_fragment(p, "odd", 2));
    one_answer(p, "abolish(step/2).");
    assert(!cetta_prolog_datalog_fragment(p, "route", 2));
    one_answer(p, "assertz((step(X,Y):-arc(X,Y))).");
    assert(cetta_prolog_datalog_fragment(p, "route", 2));
}

static void check_update_view(PlSession *p) {
    assert(!cetta_prolog_load(
        p, NULL,
        ":- dynamic(version/1). version(a). version(b). version(b). "
        "renew(a):- !,once(retract(version(b))),assertz(version(b)),churn(1200). "
        "renew(_)."));
    assert(!cetta_prolog_query(p, "retract(version(X)),renew(X)."));
    unsigned answers = 0, pauses = 0;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 37);
        if (state == PL_DONE)
            break;
        assert(state == PL_ANSWER || state == PL_PENDING);
        if (state == PL_PENDING)
            pauses++;
        else
            answers++;
        assert(answers + pauses < 2000);
    }
    assert(answers == 3 && pauses > 100);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,version(X),[b]).");
    assert(cetta_prolog_datalog_fragment(p, "version", 1));
    assert(!cetta_prolog_query(p, "asserta(version(c)),version(X),churn(1200)."));
    assert(cetta_prolog_next(p, 100000) == PL_ANSWER);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,version(X),[c,b]).");
}

static void check_atoms(PlSession *p) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena args, answers;
    arena_init_detached(&args);
    arena_init_detached(&answers);
    assert(!cetta_prolog_query(p, "X=Y, var(_)."));
    assert(cetta_prolog_next(p, 100) == PL_ANSWER);
    Atom *bindings = cetta_prolog_answer_atom(p, &answers);
    assert(bindings && bindings->kind == ATOM_EXPR && bindings->expr.len == 3);
    cetta_prolog_close(p);
    Atom *first = bindings->expr.elems[1], *tail = bindings->expr.elems[2];
    Atom *second = tail->expr.elems[1];
    assert(!strcmp(atom_name_cstr(first->expr.elems[1]), "X"));
    assert(!strcmp(atom_name_cstr(second->expr.elems[1]), "Y"));
    assert(first->expr.elems[2] == second->expr.elems[2]);
    assert(!strcmp(atom_name_cstr(tail->expr.elems[2]), "[]"));
    assert(!cetta_prolog_query(p, "X is 3/0."));
    assert(cetta_prolog_next(p, 100) == PL_EXCEPTION);
    Atom *error = cetta_prolog_exception_atom(p, &answers);
    cetta_prolog_close(p);
    assert(error && error->kind == ATOM_EXPR);
    assert(!strcmp(atom_name_cstr(error->expr.elems[0]), "error"));
    assert(!strcmp(atom_name_cstr(error->expr.elems[1]->expr.elems[0]), "evaluation_error"));
    assert(!cetta_prolog_exception_atom(p, &answers));
    Atom *x = atom_var_with_id(&args, "X", fresh_var_id());
    Atom *goal = atom_expr3(&args, atom_symbol(&args, "path"), atom_symbol(&args, "a"), x);
    Atom *projection = atom_expr3(&args, atom_symbol(&args, "pair"), x, x);
    assert(cetta_prolog_query_atoms(p, goal, projection));
    arena_free(&args);
    Atom *rows[3];
    for (size_t i = 0; i < 3; i++) {
        assert(cetta_prolog_next(p, 100) == PL_ANSWER);
        rows[i] = cetta_prolog_answer_atom(p, &answers);
        assert(rows[i] && rows[i]->kind == ATOM_EXPR && rows[i]->expr.len == 3);
        assert(rows[i]->expr.elems[1] == rows[i]->expr.elems[2]);
    }
    assert(cetta_prolog_next(p, 100) == PL_DONE);
    cetta_prolog_close(p);
    assert(!strcmp(atom_name_cstr(rows[0]->expr.elems[1]), "b"));
    assert(!strcmp(atom_name_cstr(rows[1]->expr.elems[1]), "d"));
    assert(!strcmp(atom_name_cstr(rows[2]->expr.elems[1]), "c"));
    arena_init_detached(&args);
    x = atom_var_with_id(&args, "X", fresh_var_id());
    assert(!cetta_prolog_load(p, NULL,
                              "down(0):-!. down(N):-M is N-1,down(M). "
                              "kept(X):-(X=a;X=b),catch((down(14000),throw(ok)),ok,true)."));
    goal = atom_expr2(&args, atom_symbol(&args, "kept"), x);
    projection = atom_expr3(&args, atom_symbol(&args, "pair"), x, x);
    assert(cetta_prolog_query_atoms(p, goal, projection));
    for (unsigned i = 0; i < 2; i++) {
        unsigned pauses = 0;
        PlStatus state;
        do {
            state = cetta_prolog_next(p, 127);
            if (state == PL_PENDING)
                pauses++;
        } while (state == PL_PENDING);
        assert(pauses && state == PL_ANSWER);
        rows[i] = cetta_prolog_answer_atom(p, &answers);
        assert(rows[i] && rows[i]->expr.elems[1] == rows[i]->expr.elems[2]);
    }
    assert(cetta_prolog_next(p, 100) == PL_DONE);
    cetta_prolog_close(p);
    assert(!strcmp(atom_name_cstr(rows[0]->expr.elems[1]), "a"));
    assert(!strcmp(atom_name_cstr(rows[1]->expr.elems[1]), "b"));
    const uint8_t bytes[] = {'a', 0, 'b'};
    SymbolId id = symbol_intern_bytes(&symbols, bytes, sizeof(bytes));
    Atom *with_zero = atom_symbol_id(&args, id);
    goal = atom_expr3(&args, atom_symbol(&args, "="), x, with_zero);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    Atom *back = cetta_prolog_answer_atom(p, &answers);
    assert(back && back->kind == ATOM_SYMBOL && atom_symbol_current_id(back) == id);
    cetta_prolog_close(p);
    const uint8_t invalid[] = {'a', 0xc0, 0x80, 'b'};
    Atom *bad = atom_symbol_id(&args, symbol_intern_bytes(&symbols, invalid, sizeof(invalid)));
    assert(!cetta_prolog_query_atoms(p, goal, bad));
    assert(!cetta_prolog_query_atoms(p, atom_expr2(&args, bad, x), x));
    Atom *fx = atom_expr2(&args, atom_symbol(&args, "f"), x);
    Atom *cycle_goal = atom_expr3(&args, atom_symbol(&args, "="), x, fx);
    Atom *delay = atom_expr2(&args, atom_symbol(&args, "down"), atom_int(&args, 18000));
    goal = atom_expr3(&args, atom_symbol(&args, ","), cycle_goal, delay);
    assert(cetta_prolog_query_atoms(p, goal, x));
    PlStatus status;
    size_t steps = 0;
    do {
        status = cetta_prolog_next(p, 1);
        assert(++steps < 200000);
    } while (status == PL_PENDING);
    assert(status == PL_ANSWER && steps > 18000);
    Atom *moved = cetta_prolog_answer_atom(p, &answers);
    assert(moved && atom_is_rational_node(moved));
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    /* Reimport the projected graph and check its actual functor and back edge. */
    goal = atom_expr3(&args, atom_symbol(&args, "="), x, moved);
    goal = atom_expr3(&args, atom_symbol(&args, ","), goal,
                      atom_expr3(&args, atom_symbol(&args, "=="), x, fx));
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    cetta_prolog_close(p);
    goal = cycle_goal;
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    Atom *cycle = cetta_prolog_answer_atom(p, &answers);
    assert(cycle && atom_is_rational_node(cycle));
    cetta_prolog_close(p);
    goal = atom_expr3(&args, atom_symbol(&args, "="), x, cycle);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    assert(atom_is_rational_node(cetta_prolog_answer_atom(p, &answers)));
    cetta_prolog_close(p);
    Atom *f = atom_symbol(&args, "f");
    Atom *shared = atom_symbol(&args, "leaf");
    for (int i = 0; i < 2048; i++)
        shared = atom_expr3(&args, f, shared, shared);
    goal = atom_expr3(&args, atom_symbol(&args, "="), x, shared);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    Atom *out = cetta_prolog_answer_atom(p, &answers);
    cetta_prolog_close(p);
    for (int i = 0; i < 2048; i++) {
        assert(out && out->kind == ATOM_EXPR && out->expr.len == 3);
        assert(out->expr.elems[1] == out->expr.elems[2]);
        out = out->expr.elems[1];
    }
    assert(!strcmp(atom_name_cstr(out), "leaf"));
    Atom *deep = x;
    for (int i = 0; i < 2048; i++)
        deep = atom_expr2(&args, f, deep);
    goal = atom_expr3(&args, atom_symbol(&args, "="), x, deep);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    out = cetta_prolog_answer_atom(p, &answers);
    assert(out && atom_is_rational_node(out));
    cetta_prolog_close(p);
    arena_free(&args);
    arena_free(&answers);
    g_symbols = NULL;
    symbol_table_free(&symbols);
}
static void expect_public(PlClauseView *view, const char *names) {
    const Space *space = cetta_prolog_clause_space(view);
    assert(space && space_length64(space) == strlen(names));
    for (size_t i = 0; names[i]; i++) {
        Atom *rule = space_get_at64(space, i);
        assert(rule && rule->kind == ATOM_EXPR && rule->expr.len == 3);
        assert(!strcmp(atom_name_cstr(rule->expr.elems[0]), ":-"));
        assert(!strcmp(atom_name_cstr(rule->expr.elems[2]), "true"));
        Atom *head = rule->expr.elems[1];
        assert(head->kind == ATOM_EXPR && head->expr.len == 2);
        assert(!strcmp(atom_name_cstr(head->expr.elems[0]), "p"));
        const char *atom = atom_name_cstr(head->expr.elems[1]);
        assert(atom[0] == names[i] && !atom[1]);
    }
}

/* Two equal facts have one syntax id and two independently erasable lives.
 * The query and the atom-space reader both start before the host edits. */
static void check_space(void) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(domain && cetta_term_domain_enter(domain, &scope));
    PlSession *p =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO_STRICT);
    PlSession *other =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && other);
    assert(!cetta_prolog_load(p, NULL,
                              ":- dynamic(p/1). p(a). p(b). p(a). "
                              "hidden(X) :- p(X). again(X) :- p(X)."));
    PlClauseView *program = cetta_prolog_clauses(p, PL_PROGRAM_CLAUSES);
    const Space *whole = cetta_prolog_clause_space(program);
    assert(whole && space_length64(whole) == 5);
    PlClauseRef hidden;
    assert(cetta_prolog_clause_ref(program, 3, &hidden) && !cetta_prolog_erase(p, hidden));
    Atom *rule = space_get_at64(whole, 3);
    Atom *first = rule->expr.elems[1]->expr.elems[1], *second = rule->expr.elems[2]->expr.elems[1];
    assert(first->kind == ATOM_VAR && second->kind == ATOM_VAR &&
           var_id_eq(first->var_id, second->var_id));
    Arena activation;
    arena_init_detached(&activation);
    Atom *left = cetta_prolog_clause_instance(program, 3, &activation);
    Atom *right = cetta_prolog_clause_instance(program, 3, &activation);
    assert(left && right);
    VarId x = left->expr.elems[1]->expr.elems[1]->var_id;
    assert(var_id_eq(x, left->expr.elems[2]->expr.elems[1]->var_id));
    assert(!var_id_eq(x, right->expr.elems[1]->expr.elems[1]->var_id));
    assert(!cetta_frame_identity_is_none(x.epoch));
    arena_free(&activation);
    PlClauseView *old = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    expect_public(old, "aba");
    const Space *space = cetta_prolog_clause_space(old);
    assert(space_get_atom_id_at64(space, 0) == space_get_atom_id_at64(space, 2));
    PlClauseRef a1, a2, last;
    assert(cetta_prolog_clause_ref(old, 0, &a1) && cetta_prolog_clause_ref(old, 2, &a2));
    assert(a1.birth != a2.birth && !cetta_prolog_erase(other, a1));
    Arena tmp, answers;
    arena_init_detached(&tmp);
    arena_init_detached(&answers);
    Atom *v = atom_var_with_id(&tmp, "X", fresh_var_id()), *pred = atom_symbol(&tmp, "p");
    assert(cetta_prolog_query_atoms(p, atom_expr2(&tmp, pred, v), v));
    assert(cetta_prolog_next(p, 32) == PL_ANSWER);
    assert(!strcmp(atom_name_cstr(cetta_prolog_answer_atom(p, &answers)), "a"));
    assert(cetta_prolog_erase(p, a1) && cetta_prolog_erase(p, a2));
    assert(cetta_prolog_assert_atom(p, atom_expr2(&tmp, pred, atom_symbol(&tmp, "z")), true, NULL));
    assert(
        cetta_prolog_assert_atom(p, atom_expr2(&tmp, pred, atom_symbol(&tmp, "a")), false, &last));
    assert(last.birth != a1.birth && !cetta_prolog_erase(p, a1));
    assert(!cetta_prolog_assert_atom(p, atom_symbol(&tmp, "true"), true, NULL));
    PlClauseView *fresh = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    expect_public(fresh, "zba");
    expect_public(old, "aba");
    assert(cetta_prolog_next(p, 32) == PL_ANSWER);
    assert(!strcmp(atom_name_cstr(cetta_prolog_answer_atom(p, &answers)), "b"));
    assert(cetta_prolog_next(p, 32) == PL_ANSWER);
    assert(!strcmp(atom_name_cstr(cetta_prolog_answer_atom(p, &answers)), "a"));
    assert(cetta_prolog_next(p, 32) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,hidden(X),[z,b,a]).");
    one_answer(p, "retract(p(b)),asserta(p(y)),assertz(p(b)).");
    PlClauseView *after = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    expect_public(after, "yzab");
    assert(!cetta_prolog_load(
        p, NULL, "change(0):-!. change(N):-assertz(tmp(N)),retract(tmp(N)),M is N-1,change(M)."));
    one_answer(p, "change(1400).");
    assert(cetta_prolog_erase(p, last));
    one_answer(p, "findall(X,p(X),[y,z,b]).");
    arena_free(&tmp);
    arena_free(&answers);
    cetta_prolog_free(other);
    cetta_prolog_free(p);
    assert(term_universe_collect(cetta_term_domain_universe(domain), NULL));
    expect_public(old, "aba");
    expect_public(fresh, "zba");
    cetta_prolog_clauses_free(program);
    cetta_prolog_clauses_free(old);
    cetta_prolog_clauses_free(fresh);
    cetta_prolog_clauses_free(after);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(domain);
}

/* The presentation order and an occurrence's identity survive different
 * changes. Hold both a reader and an invocation across large erasures,
 * front and back insertions, and collection. */
static void check_ordered_edits(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p =
        cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    Arena a;
    arena_init_detached(&a);
    enum { initial = 4353, later = 129, total = initial + later };
    PlClauseRef *ref = calloc(total, sizeof(*ref));
    assert(p && ref);
    Atom *id = atom_symbol(&a, "row"), *x = atom_var_with_id(&a, "X", fresh_var_id());
    for (unsigned i = 0; i < initial; ++i)
        assert(cetta_prolog_assert_atom(p, atom_expr2(&a, id, atom_int(&a, i % 17)),
                                        false, &ref[i]));
    PlClauseView *old = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    Atom *read = atom_expr3(&a, atom_symbol(&a, "clause"), atom_expr2(&a, id, x),
                            atom_symbol(&a, "true"));
    assert(old && cetta_prolog_query_atoms(p, read, x));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_answer_atom(p, &a)->ground.ival == 0);
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    CettaOwnedContinuation held = {0};
    assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
    for (unsigned i = initial; i--;)
        if (i % 3 != 1)
            assert(cetta_prolog_erase(p, ref[i]) && !cetta_prolog_erase(p, ref[i]));
    for (unsigned i = initial; i < total; ++i)
        assert(cetta_prolog_assert_atom(p, atom_expr2(&a, id, atom_int(&a, i % 17)),
                                        i % 2, &ref[i]));
    PlClauseView *after = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    assert(after && cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
    for (unsigned i = 1; i < initial; ++i) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(cetta_prolog_answer_atom(p, &a)->ground.ival == i % 17);
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "garbage_collect_clauses.");
    assert(cetta_prolog_erase(p, ref[1]));
    const Space *rows = cetta_prolog_clause_space(after);
    unsigned at = 0;
    for (unsigned pass = 0; pass < 2; pass++)
        for (unsigned j = 0; j < total; j++) {
            unsigned i = pass ? j : total - 1 - j;
            bool front = i >= initial && i % 2;
            if ((i < initial && i % 3 != 1) || front == (bool)pass)
                continue;
            PlClauseRef r;
            assert(cetta_prolog_clause_ref(after, at, &r) && r.birth == ref[i].birth);
            Atom *head = space_get_at64(rows, at++)->expr.elems[1];
            assert(head->expr.elems[1]->ground.ival == i % 17);
        }
    assert(space_length64(rows) == at);
    assert(space_length64(cetta_prolog_clause_space(old)) == initial);
    cetta_prolog_clauses_free(after);
    cetta_prolog_clauses_free(old);
    free(ref);
    arena_free(&a);
    cetta_prolog_free(p);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

/* A host publication can introduce a permanent field assignment.
 * The old invocation retains its alternatives, but a pending invocation
 * sees the new body and keeps the write through an older disjunction. */
static void check_published_operation(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p =
        cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !cetta_prolog_load(p, NULL,
        ":- dynamic edit/1. edit(_). edit(_). "
        "open(X) :- B=box(old), (edit(B),X=ready ; X=B). "
        "pending(X) :- B=box(old), (X=ready ; edit(B),fail ; X=B)."));
    Arena a;
    arena_init_detached(&a);
    Atom *v = atom_var_with_id(&a, "B", fresh_var_id());
    Atom *args[] = {atom_symbol(&a, "nb_setarg"), atom_int(&a, 1), v, atom_symbol(&a, "new")};
    Atom *rule = atom_expr3(&a, atom_symbol(&a, ":-"),
                            atom_expr2(&a, atom_symbol(&a, "edit"), v), atom_expr(&a, args, 4));
    for (unsigned pending = 0; pending < 2; ++pending) {
        Atom *query = atom_expr2(&a, atom_symbol(&a, pending ? "pending" : "open"), v);
        assert(cetta_prolog_query_atoms(p, query, v));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), "ready"));
        CettaContinuationMachine machine = cetta_prolog_machine(p);
        CettaOwnedContinuation held = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        PlClauseRef ref;
        assert(cetta_prolog_assert_atom(p, rule, false, &ref));
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        if (!pending) {
            assert(cetta_prolog_next(p, -1) == PL_ANSWER);
            assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), "ready"));
        }
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *box = atom_expr2(&a, atom_symbol(&a, "box"), atom_symbol(&a, pending ? "new" : "old"));
        assert(atom_eq(cetta_prolog_answer_atom(p, &a), box));
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
        assert(cetta_prolog_erase(p, ref));
    }
    arena_free(&a);
    cetta_prolog_free(p);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_collection_pages(void) {
    Pl *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump))
        abort();
    PlCollectionPages table = {0};
    CettaFrameIdentity frames[2];
    assert(cetta_frame_identity_acquire(&frames[0]));
    assert(cetta_frame_identity_acquire(&frames[1]));
    enum { GROUPS = 100 };
    /* Every page displaces the same hint. The second frame reuses
     * the first one's slot numbers. Both edges must survive growth. */
    for (unsigned j = 0; j < 2; ++j) {
        for (unsigned i = 0; i < GROUPS; ++i) {
            uint64_t base = (uint64_t)i * PL_PAGE_SLOTS * PL_PAGE_HINTS;
            VarId id = {base, frames[j]};
            assert(!pl_page_read(p, &table, id));
            *pl_page_slot(p, &table, id, true) = 1u + i + j * GROUPS;
        }
    }
    assert(table.count == 2 * GROUPS && table.pages[0].first == 0);
    for (unsigned i = 0; i < GROUPS; ++i) {
        uint64_t base = (uint64_t)i * PL_PAGE_SLOTS * PL_PAGE_HINTS;
        VarId last = {base + PL_PAGE_SLOTS - 1, frames[0]};
        *pl_page_slot(p, &table, last, true) = 1000u + i;
        assert(!pl_page_read(p, &table, (VarId){base + 1, frames[0]}));
        assert(!pl_page_read(p, &table, (VarId){last.base, frames[1]}));
        assert(pl_page_read(p, &table, (VarId){base, frames[0]}) == 1u + i);
        assert(pl_page_read(p, &table, (VarId){base, frames[1]}) == 1u + i + GROUPS);
        assert(pl_page_read(p, &table, last) == 1000u + i);
    }
    *pl_page_slot(p, &table, var_id_from_base(UINT64_MAX), true) = 7;
    *pl_page_slot(p, &table, VAR_ID_NONE, true) = 9;
    assert(pl_page_read(p, &table, var_id_from_base(UINT64_MAX)) == 7);
    assert(pl_page_read(p, &table, VAR_ID_NONE) == 9);
    assert(!pl_page_read(p, &table, var_id_from_base(UINT32_MAX)));
    pl_release_pages(&table);
    cetta_frame_identity_release(frames[1]);
    cetta_frame_identity_release(frames[0]);
    pl_leave(&guard);
    cetta_prolog_free(p);
    puts("PASS: sparse and expanded collection pages, frame separation and high coordinates");
}

static void retain_integer(void *owner) {
    ++*(unsigned *)owner;
}
static void release_integer(void *owner) {
    assert(*(unsigned *)owner > 0);
    --*(unsigned *)owner;
}

static Term *repeated_number(Pl *p) {
    /* A fan of aliases in one graph pays for only one copy. */
    Term *fan = functor(p, "fan", 513), *one = integer(p, 65535);
    for (unsigned i = 0; i < 512; ++i)
        *pl_arg_slot(fan, i) = one;
    *pl_arg_slot(fan, 512) = variable(p);
    Term *graph = pl_copy(p, &p->db, fan, true);
    assert(raw_arg(graph, 0) == raw_arg(graph, 511));
    Term *pair = binary(p, "pair", integer(p, 65535), integer(p, 65535));
    Term *first = pl_copy(p, &p->db, pair, true);
    assert(!pl_session_integer(p, raw_arg(first, 0)));
    for (unsigned i = 0; i < 256; ++i)
        pl_copy(p, &p->db, pair, true);
    Term *x = pl_copy(p, &p->db, pair, true);
    Term *y = pl_copy(p, &p->db, pair, true);
    Term *leaf = raw_arg(x, 0);
    assert(x != y && leaf == raw_arg(x, 1) && leaf == raw_arg(y, 0));
    assert(pl_session_integer(p, leaf) && pl_i64(leaf) == 65535);
    Term *other = binary(p, "pair", integer(p, -1), integer(p, 131071));
    other = pl_copy(p, &p->db, other, true);
    assert(pl_i64(raw_arg(other, 0)) == -1 && pl_i64(raw_arg(other, 1)) == 131071);
    assert(raw_arg(other, 0) != leaf && raw_arg(other, 1) != leaf);
    Term *nested = binary(p, "branch", pair, variable(p));
    nested = pl_copy(p, &p->db, nested, true);
    assert(raw_arg(raw_arg(nested, 0), 0) == leaf);
    assert(raw_arg(pl_copy(p, &p->db, pair, false), 0) != leaf);
    assert(raw_arg(pl_copy(p, &p->clauses->arena, pair, true), 0) != leaf);
    return leaf;
}

static void check_integer_templates(void) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(domain && cetta_term_domain_enter(domain, &scope));
    Pl *p = cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    Pl *q = cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && q);
    Term *leaf = repeated_number(p), *other = repeated_number(q);
    assert(leaf != other && !pl_session_integer(p, other));

    /* A first read through a promoted predicate must not make the
     * shared integer depend on the lifetime of a movable store. */
    Arena temporary;
    arena_init_detached(&temporary);
    Atom *plain = pl_closed_atom(p, &temporary, leaf);
    assert(plain && arena_owns_ptr(&p->db, plain));
    arena_free(&temporary);
    assert(atom_is_plain_integer(plain) && plain->ground.ival == 65535);

    unsigned holds = 0;
    Atom *handle = atom_native_handle_identifier(p->heap, 65535, &holds,
                                                  retain_integer, release_integer);
    assert(handle);
    Term *pair = binary(p, "pair", pl_owned_leaf(p, handle), integer(p, 65535));
    Term *out = pl_copy(p, &p->db, pair, true);
    assert(raw_arg(out, 0) != leaf && raw_arg(out, 1) == leaf);
    assert(atom_native_handle_identifier_matches(pl_kept_atom(raw_arg(out, 0)), &holds,
                                                  retain_integer, release_integer));
    assert(holds > 0);
    cetta_prolog_free(p);
    assert(holds == 0 && pl_i64(other) == 65535);
    cetta_prolog_free(q);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(domain);
    puts("PASS: shared plain integers, distinct session and handle lifetimes");
}

static void check_domain(void) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    assert(domain);
    CettaTermDomainScope scope = {0};
    assert(cetta_term_domain_enter(domain, &scope));
    PlSession *a =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *b =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO_STRICT);
    assert(a && b && cetta_prolog_term_domain(a) == domain &&
           cetta_prolog_term_domain(b) == domain);
    cetta_term_domain_release(domain);
    assert(!symbol_lookup_cstr(g_symbols, "shared_symbol_probe"));
    assert(!cetta_prolog_load(a, NULL, "shared_symbol_probe('a\\x0\\b')."));
    assert(symbol_lookup_cstr(g_symbols, "shared_symbol_probe"));
    one_answer(b, "\\+current_predicate(shared_symbol_probe/1).");
    SymbolId z = symbol_try_intern_bytes(g_symbols, (const uint8_t *)"a\0b", 3);
    assert(z && symbol_len(g_symbols, z) == 3);
    Arena args, answers;
    arena_init_detached(&args);
    arena_init_detached(&answers);
    Atom *v = atom_var_with_id(&args, "V", fresh_var_id());
    Atom *goal = atom_expr2(&args, atom_symbol(&args, "shared_symbol_probe"), v);
    assert(cetta_prolog_query_atoms(a, goal, v));
    arena_free(&args);
    assert(cetta_prolog_next(a, 16) == PL_ANSWER);
    Atom *answer = cetta_prolog_answer_atom(a, &answers);
    cetta_prolog_free(a);
    assert(answer && answer->kind == ATOM_SYMBOL && atom_symbol_current_id(answer) == z);
    arena_free(&answers);
    cetta_term_domain_leave(&scope);
    one_answer(b, "atom(''),atom('a\\x0\\b').");
    cetta_prolog_free(b);
}

static void check_direct(void) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(domain && cetta_term_domain_enter(domain, &scope));
    PlSession *p =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && !cetta_prolog_load(
                    p, NULL,
                    ":- dynamic(k/2). k(a,f(a)). k(b,f(c)). k(1,f(1.0)). k(d,f(d)). k(d,f(d)). "
                    "number_key(1,i). number_key(1.0,r). number_key(-0.0,z). "
                    "filter(a,f(g(a))). filter(b,f(g(b))). filter(b,f(h(b))). filter(c,f(g(c))). "
                    "partial(a,f(g(a,b))). partial(b,f(g(b,c))). "
                    "partial(b,f(h(b,d))). partial(c,f(g(c,e)))."));
    Arena a, answers;
    arena_init_detached(&a);
    arena_init_detached(&answers);
    Atom *x = atom_var_with_id(&a, "V", fresh_var_id()),
         *y = atom_var_with_id(&a, "V", fresh_var_id());
    Atom *k = atom_symbol(&a, "k"), *f = atom_symbol(&a, "f");
    Atom *goal = atom_expr3(&a, k, x, atom_expr2(&a, f, x));
    Atom *pair = atom_expr3(&a, atom_symbol(&a, "pair"), y, y);
    Atom *projection = atom_expr3(&a, atom_symbol(&a, "row"), x, pair);
    assert(cetta_prolog_query_atoms(p, goal, projection));
    assert(cetta_prolog_next(p, 0) == PL_PENDING);
    Atom *front = atom_symbol(&a, "front");
    assert(cetta_prolog_assert_atom(p, atom_expr3(&a, k, front, atom_expr2(&a, f, front)), true,
                                    NULL));
    Atom *saved = NULL;
    VarId last = y->var_id;
    const char *names[] = {"front", "a", "d", "d"};
    unsigned pos = 0, waits = 0;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        if (state == PL_PENDING) {
            assert(++waits < 8);
            continue;
        }
        assert(state == PL_ANSWER && pos < 4);
        Atom *row = cetta_prolog_answer_atom(p, &answers);
        assert(row && row->kind == ATOM_EXPR && row->expr.len == 3);
        assert(atom_is_symbol(row->expr.elems[1], names[pos]));
        Atom *two = row->expr.elems[2];
        assert(two->expr.elems[1]->kind == ATOM_VAR);
        VarId now = two->expr.elems[1]->var_id;
        assert(var_id_eq(now, two->expr.elems[2]->var_id) && !var_id_eq(last, now));
        last = now;
        if (!pos++) {
            saved = row;
            assert(term_universe_collect(cetta_term_domain_universe(domain), NULL));
        }
    }
    assert(pos == 4 && waits);
    cetta_prolog_close(p);
    Atom *num = atom_symbol(&a, "number_key");
    Atom *inputs[] = {atom_int(&a, 1), atom_float(&a, 1.0), atom_float(&a, 0.0)};
    const char *kinds[] = {"i", "r", "z"};
    for (unsigned i = 0; i < 3; i++) {
        assert(cetta_prolog_query_atoms(p, atom_expr3(&a, num, inputs[i], x), x));
        assert(cetta_prolog_next(p, 10) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &answers), kinds[i]));
        assert(cetta_prolog_next(p, 10) == PL_DONE);
        cetta_prolog_close(p);
    }
    Atom *b = atom_symbol(&a, "b");
    Atom *nested = atom_expr2(&a, f, atom_expr2(&a, atom_symbol(&a, "g"), b));
    Atom *probe = atom_expr3(&a, atom_symbol(&a, "filter"), x, nested);
    /* A partial compound leaves the deep discrimination to the shared
     * selector. A fully determined key reuses the load-time posting. */
    Atom *open = atom_expr3(&a, atom_symbol(&a, "partial"), x,
                            atom_expr2(&a, f, atom_expr3(&a, atom_symbol(&a, "g"), b, y)));
    assert(cetta_prolog_query_atoms(p, open, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    assert(atom_is_symbol(cetta_prolog_answer_atom(p, &answers), "b"));
    assert(cetta_prolog_next(p, 10) == PL_DONE);
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, probe, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    assert(atom_is_symbol(cetta_prolog_answer_atom(p, &answers), "b"));
    assert(cetta_prolog_next(p, 10) == PL_DONE);
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, probe, x));
    refuse_match = true;
    assert(cetta_prolog_next(p, 10) == PL_EXCEPTION && !refuse_match);
    Atom *fault = cetta_prolog_exception_atom(p, &answers);
    assert(fault && atom_is_symbol(fault->expr.elems[1]->expr.elems[0], "resource_error"));
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, probe, x));
    cetta_term_domain_leave(&scope);
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    CettaTermDomain *other = cetta_term_domain_new_default(false);
    CettaTermDomainScope foreign = {0};
    assert(other && cetta_term_domain_enter(other, &foreign));
    assert(atom_is_symbol(cetta_prolog_answer_atom(p, &answers), "b"));
    cetta_term_domain_leave(&foreign);
    cetta_term_domain_release(other);
    cetta_prolog_close(p);
    assert(cetta_term_domain_enter(domain, &scope));
    /* Entering a predicate after an edit needs its new rule, even when
     * only facts were visible at query construction. */
    assert(cetta_prolog_query_atoms(p, goal, x));
    Atom *r = atom_symbol(&a, "rule");
    Atom *head = atom_expr3(&a, k, r, atom_expr2(&a, f, r));
    Atom *rule = atom_expr3(&a, atom_symbol(&a, ":-"), head, atom_symbol(&a, "!"));
    PlClauseRef ref;
    assert(cetta_prolog_assert_atom(p, rule, true, &ref));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    assert(atom_is_symbol(cetta_prolog_answer_atom(p, &answers), "rule"));
    assert(cetta_prolog_next(p, 10) == PL_DONE);
    cetta_prolog_close(p);
    assert(cetta_prolog_erase(p, ref));
    assert(cetta_prolog_query_atoms(p, goal, x));
    arena_free(&a);
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    cetta_prolog_free(p);
    assert(atom_is_symbol(saved->expr.elems[1], "front"));
    arena_free(&answers);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(domain);
}

static void check_continuations(void) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(domain && cetta_term_domain_enter(domain, &scope));
    PlSession *p =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *other =
        cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && other &&
           !cetta_prolog_load(p, NULL,
                              ":- dynamic(v/1). v(a). v(b). v(b). "
                              "once1(X):-v(X),!. test(Z):-assertz(fired),findall(X,v(X),[a,b,b]), "
                              "catch((once1(Y),throw(ok(Y))),ok(Z),true)."));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    CettaOwnedContinuation paused = {0}, spare = {0};
    CettaContinuationStore queue;
    cetta_continuation_store_init(&queue);
    assert(cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_INVALIDATED);
    assert(!cetta_prolog_query(p, "test(a)."));
    unsigned steps = 0, answers = 0;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        assert(state == PL_PENDING || state == PL_ANSWER);
        answers += state == PL_ANSWER;
        assert(++steps < 100 &&
               cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_READY);
        assert(cetta_continuation_capture(machine, &spare) == CETTA_CONTINUATION_DEFERRED);
        assert(cetta_continuation_store_append(&queue, &paused) && !paused.payload);
        size_t shared, exclusive;
        assert(cetta_continuation_store_storage(&queue, &shared, &exclusive) && exclusive);
        assert(cetta_prolog_next(p, -1) == PL_PENDING);
        assert(cetta_prolog_query(p, "fail.") != 0);
        assert(cetta_continuation_store_take(&queue, 0, &paused));
        assert(cetta_continuation_restore(cetta_prolog_machine(other), &paused) ==
               CETTA_CONTINUATION_INVALIDATED);
        assert(cetta_continuation_restore(machine, &paused) == CETTA_CONTINUATION_READY);
        assert(!paused.payload &&
               cetta_continuation_restore(machine, &paused) == CETTA_CONTINUATION_UNSUPPORTED);
    }
    assert(steps > 10 && answers == 1);
    cetta_prolog_close(p);
    one_answer(p, "findall(t,fired,[t]).");

    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()), *v = atom_symbol(&a, "v");
    Atom *goal = atom_expr2(&a, v, x);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 10) == PL_ANSWER);
    assert(cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_READY);
    assert(!cetta_prolog_answer_atom(p, &a));
    PlClauseView *view = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    PlClauseRef old;
    assert(cetta_prolog_clause_ref(view, 1, &old));
    assert(cetta_prolog_erase(p, old));
    cetta_prolog_clauses_free(view);
    assert(cetta_prolog_assert_atom(p, atom_expr2(&a, v, atom_symbol(&a, "c")), true, NULL));
    assert(term_universe_collect(cetta_term_domain_universe(domain), NULL));
    assert(cetta_continuation_restore(machine, &paused) == CETTA_CONTINUATION_READY);
    assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), "a"));
    for (unsigned i = 0; i < 2; i++) {
        assert(cetta_prolog_next(p, 10) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), "b"));
    }
    assert(cetta_prolog_next(p, 10) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,v(X),[c,a,b]).");
    assert(!cetta_prolog_query(p, "assertz(kept),repeat."));
    assert(cetta_prolog_next(p, 2) == PL_PENDING);
    assert(cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_READY);
    assert(cetta_continuation_store_append(&queue, &paused));
    cetta_continuation_store_destroy(&queue);
    one_answer(p, "findall(t,kept,[t]).");
    assert(!cetta_prolog_query(p, "v(X)."));
    assert(cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_READY);
    cetta_prolog_close(p);
    assert(!cetta_prolog_query(p, "true."));
    assert(cetta_continuation_restore(machine, &paused) == CETTA_CONTINUATION_INVALIDATED);
    cetta_owned_continuation_destroy(&paused);
    assert(cetta_prolog_next(p, 1) == PL_ANSWER);
    assert(cetta_continuation_capture(machine, &paused) == CETTA_CONTINUATION_READY);
    cetta_prolog_free(p);
    assert(cetta_continuation_restore(cetta_prolog_machine(other), &paused) ==
           CETTA_CONTINUATION_INVALIDATED);
    cetta_owned_continuation_destroy(&paused);
    cetta_prolog_free(other);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(domain);
}

static void check_graph_transport(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    Arena a;
    arena_init_detached(&a);
    PlSession *other = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    CettaTermGraph *graph = term_graph_new();
    Atom *f = atom_symbol(&a, "f"), *pair = atom_symbol(&a, "pair");
    assert(other && graph);
    uint32_t node = term_graph_add_compound(graph, atom_symbol_current_id(f), 2u);
    uint32_t v = term_graph_add_param(graph, 0u);
    assert(term_graph_set_child(graph, node, 0u, v) && term_graph_set_child(graph, node, 1u, v));
    assert(term_graph_seal(graph));
    Atom *a0 = atom_symbol(&a, "a"), *b0 = atom_symbol(&a, "b");
    Atom *fa = term_graph_node_value(&a, graph, node, (Atom *[]){a0});
    Atom *fb = term_graph_node_value(&a, graph, node, (Atom *[]){b0});
    Atom *bare = atom_term_graph(&a, graph, node);
    Atom *hole = atom_term_graph(&a, graph, v);
    term_graph_release(graph);
    Atom *plain = atom_expr3(&a, f, a0, a0);
    Atom *probe = atom_expr3(&a, atom_symbol(&a, "="), fa, plain);
    assert(cetta_prolog_query_atoms(other, probe, atom_expr3(&a, pair, fa, fb)));
    assert(cetta_prolog_next(other, 1) == PL_ANSWER);
    Atom *result = cetta_prolog_answer_atom(other, &a);
    assert(result && atom_eq(result->expr.elems[1], plain));
    assert(atom_eq(result->expr.elems[2], atom_expr3(&a, f, b0, b0)));
    cetta_prolog_close(other);
    assert(
        cetta_prolog_query_atoms(other, atom_symbol(&a, "true"), atom_expr3(&a, pair, bare, bare)));
    assert(cetta_prolog_next(other, 1) == PL_ANSWER);
    result = cetta_prolog_answer_atom(other, &a);
    assert(result && result->expr.elems[1] == result->expr.elems[2]);
    Atom *open = result->expr.elems[1];
    assert(open->expr.elems[1]->kind == ATOM_VAR && open->expr.elems[1] == open->expr.elems[2]);
    cetta_prolog_close(other);
    assert(
        cetta_prolog_query_atoms(other, atom_symbol(&a, "true"), atom_expr3(&a, pair, hole, hole)));
    assert(cetta_prolog_next(other, 1) == PL_ANSWER);
    result = cetta_prolog_answer_atom(other, &a);
    assert(result && result->expr.elems[1] == result->expr.elems[2] &&
           result->expr.elems[1]->kind == ATOM_VAR);
    cetta_prolog_free(other);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: graph roots preserve repeated and distinct parameter assignments");
}

static void check_unification(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    Arena a, results;
    arena_init_detached(&a);
    arena_init_detached(&results);
    SearchContext search;
    assert(search_context_init(&search, NULL, &a));
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *z = atom_var_with_id(&a, "Z", fresh_var_id());
    Atom *f = atom_symbol(&a, "f"), *g = atom_symbol(&a, "g"), *leaf = atom_symbol(&a, "leaf");
    Atom *fx = atom_expr3(&a, f, x, z), *fy = atom_expr3(&a, f, y, leaf);
    Atom *gx = atom_expr2(&a, g, x);
    bool marked = false;
    CettaUnifyPolicy policy = {
        .constructors = {atom_symbol_current_id(atom_symbol(&a, "[]")), atom_symbol_current_id(atom_symbol(&a, "."))},
        .cycles = CETTA_CYCLE_REPORT,
        .leaf_equal = atom_eq,
        .marked = &marked};
    ChoicePoint initial = search_context_save(&search);
    /* The last field reads a prior binding. A reportable cycle in
     * the first field still takes precedence over that disagreement. */
    Atom *row = atom_expr(&a, (Atom *[]){f, x, y, z}, 4);
    Atom *against = atom_expr(&a, (Atom *[]){f, gx, leaf, g}, 4);
    ChoicePoint clean = search_context_save(&search);
    assert(cetta_unify_compounds(&search, z, leaf, &policy) == CETTA_UNIFY_OK);
    assert(cetta_unify_compounds(&search, row, against, &policy) == CETTA_UNIFY_OCCURS);
    policy.cycles = CETTA_CYCLE_CLOSE;
    assert(cetta_unify_compounds(&search, row, against, &policy) == CETTA_UNIFY_MISMATCH);
    assert(cetta_unify_compounds(&search, against, row, &policy) == CETTA_UNIFY_MISMATCH);
    assert(!bindings_lookup_value_id(&search.bindings.current, x->var_id).skeleton &&
           !bindings_lookup_value_id(&search.bindings.current, y->var_id).skeleton &&
           bindings_lookup_value_id(&search.bindings.current, z->var_id).skeleton == leaf);
    search_context_rollback(&search, clean);
    assert(cetta_unify_compounds(&search, row, against, &policy) == CETTA_UNIFY_OK);
    assert(bindings_lookup_value_id(&search.bindings.current, z->var_id).skeleton == g);
    search_context_rollback(&search, clean);
    policy.cycles = CETTA_CYCLE_REPORT;
    assert(cetta_unify_compounds(&search, x, fx, &policy) == CETTA_UNIFY_OCCURS);
    assert(search_context_save(&search).bindings_mark == initial.bindings_mark);
    policy.cycles = CETTA_CYCLE_FAIL;
    assert(cetta_unify_compounds(&search, x, fx, &policy) == CETTA_UNIFY_MISMATCH);
    policy.cycles = CETTA_CYCLE_CLOSE;
    assert(cetta_unify_compounds(&search, x, fx, &policy) == CETTA_UNIFY_OK);
    Bindings *b = &search.bindings.current;
    Atom *xr = cetta_unify_graph(&search, x, policy.constructors);
    assert(atom_is_rational_value(xr) && !bindings_has_loop(b));
    Atom *root = term_graph_open_compound(&a, xr, policy.constructors);
    assert(root && root->expr.len == 3 && atom_is_symbol(root->expr.elems[0], "f"));
    assert(atom_is_rational_value(root->expr.elems[1]));
    assert(var_id_eq(z->var_id, root->expr.elems[2]->var_id));
    ChoicePoint cycle = search_context_save(&search);
    assert(cetta_unify_compounds(&search, y, fy, &policy) == CETTA_UNIFY_OK);
    policy.cycles = CETTA_CYCLE_FAIL;
    assert(cetta_unify_compounds(&search, x, y, &policy) == CETTA_UNIFY_OK);
    assert(atom_is_symbol(bindings_apply_graph(b, &a, z), "leaf") && !bindings_has_loop(b));
    assert(cetta_unify_compounds(&search, x, gx, &policy) == CETTA_UNIFY_MISMATCH);
    search_context_rollback(&search, cycle);
    assert(cetta_unify_compounds(&search, z, gx, &policy) == CETTA_UNIFY_MISMATCH);
    policy.cycles = CETTA_CYCLE_CLOSE;
    assert(cetta_unify_compounds(&search, z, gx, &policy) == CETTA_UNIFY_OK);
    assert(!bindings_has_loop(b));
    assert(cetta_unify_compounds(&search, x, fx, &policy) == CETTA_UNIFY_OK);
    search_context_rollback(&search, initial);

    /* The first pair closes a cycle. A later mismatch must retract it. */
    Atom *a0 = atom_expr3(&a, f, x, leaf), *a1 = atom_expr3(&a, f, fx, g);
    ChoicePoint saved = search_context_save(&search);
    assert(cetta_unify_compounds(&search, a0, a1, &policy) == CETTA_UNIFY_MISMATCH);
    assert(search_context_save(&search).bindings_mark == saved.bindings_mark);
    Atom *fy0 = atom_expr2(&a, f, y);
    assert(cetta_unify_compounds(&search, x, fy0, &policy) == CETTA_UNIFY_OK);
    assert(cetta_unify_compounds(&search, y, gx, &policy) == CETTA_UNIFY_OK);
    Atom *edge;
    assert(cetta_unify_edge(b, y->var_id, &edge) && edge == gx && !bindings_has_loop(b));
    /* Support includes intermediate variables, even around a cycle.
       Additional roots extend the same closure. */
    CettaVarMap support = {0};
    assert(cetta_unify_support(&support, b, &y, 1));
    assert(cetta_var_map_lookup(&support, x->var_id) &&
           cetta_var_map_lookup(&support, y->var_id) &&
           !cetta_var_map_lookup(&support, z->var_id));
    assert(cetta_unify_support(&support, b, &fx, 1));
    assert(cetta_var_map_lookup(&support, z->var_id));
    cetta_var_map_free(&support);
    Atom *ring = cetta_unify_graph(&search, x, policy.constructors);
    const CettaTermGraphRef *ref = atom_term_graph_ref(ring);
    assert(ref && term_graph_node_count(ref->graph) == 2);
    uint32_t child = term_graph_child(ref->graph, ref->node, 0);
    assert(term_graph_name(ref->graph, ref->node) == atom_symbol_current_id(f) &&
           term_graph_name(ref->graph, child) == atom_symbol_current_id(g));
    assert(term_graph_child(ref->graph, child, 0) == ref->node);
    search_context_rollback(&search, saved);
    Atom *bad = atom_expr3(&a, f, x, leaf), *other = atom_expr3(&a, f, g, g);
    ChoicePoint before = search_context_save(&search);
    assert(cetta_unify_compounds(&search, bad, other, &policy) == CETTA_UNIFY_MISMATCH);
    assert(search_context_save(&search).bindings_mark == before.bindings_mark);
    assert(a.live_bytes == before.scratch_mark.live_bytes);
    assert(cetta_unify_compounds(&search, x, leaf, &policy) == CETTA_UNIFY_OK);
    search_context_rollback(&search, initial);
    search_context_free(&search);

    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p &&
           !cetta_prolog_load(
               p, NULL, "pair(X,X). pair(leaf,g(leaf)). pair(X,X). item(f(Y),Y). item(f(a),b)."));
    Atom *call = atom_expr3(&a, atom_symbol(&a, "pair"), x, gx);
    assert(cetta_prolog_query_atoms(p, call, x));
    Atom *kept = NULL;
    for (unsigned i = 0; i < 3; i++) {
        assert(cetta_prolog_next(p, 32) == PL_ANSWER);
        Atom *v = cetta_prolog_answer_atom(p, &results);
        assert(v);
        if (i == 1)
            assert(atom_is_symbol(v, "leaf"));
        else {
            assert(atom_is_rational_node(v));
            kept = v;
        }
    }
    assert(cetta_prolog_next(p, 32) == PL_DONE);
    cetta_prolog_close(p);
    /* A finite answer can depend on a hidden cycle. */
    assert(cetta_prolog_query_atoms(p, call, leaf));
    for (unsigned i = 0; i < 3; i++) {
        assert(cetta_prolog_next(p, 16) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &results), "leaf"));
    }
    assert(cetta_prolog_next(p, 16) == PL_DONE);
    cetta_prolog_close(p);
    Atom *eq = atom_expr3(&a, atom_symbol(&a, "="), x, fx);
    assert(cetta_prolog_query_atoms(p, eq, atom_expr3(&a, g, x, z)));
    assert(cetta_prolog_next(p, 0) == PL_PENDING && cetta_prolog_next(p, 1) == PL_ANSWER);
    Atom *joint = cetta_prolog_answer_atom(p, &results);
    assert(joint && atom_is_rational_value(joint));
    cetta_prolog_close(p);
    /* A projected cycle can be submitted to a second query. Its
     * parameter and the sibling field must remain the very same slot. */
    Atom *round = atom_expr3(&a, atom_symbol(&a, "="), joint, atom_expr3(&a, g, x, z));
    assert(cetta_prolog_query_atoms(p, round, atom_expr3(&a, g, x, z)));
    assert(cetta_prolog_next(p, 1) == PL_ANSWER);
    Atom *returned = cetta_prolog_answer_atom(p, &results);
    Atom *body = term_graph_open_compound(&results, returned, policy.constructors);
    assert(body && body->kind == ATOM_EXPR && body->expr.len == 3);
    Atom *loop = term_graph_open_compound(&results, body->expr.elems[1], policy.constructors);
    assert(loop && loop->kind == ATOM_EXPR && loop->expr.len == 3);
    assert(loop->expr.elems[2]->kind == ATOM_VAR && body->expr.elems[2]->kind == ATOM_VAR);
    assert(var_id_eq(loop->expr.elems[2]->var_id, body->expr.elems[2]->var_id));
    cetta_prolog_close(p);
    eq = atom_expr3(&a, atom_symbol(&a, "unify_with_occurs_check"), x, fx);
    assert(cetta_prolog_query_atoms(p, eq, x));
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    Atom *item = atom_expr3(&a, atom_symbol(&a, "item"), atom_expr2(&a, f, x), x);
    assert(cetta_prolog_query_atoms(p, item, x));
    assert(cetta_prolog_next(p, 32) == PL_ANSWER);
    assert(cetta_prolog_answer_atom(p, &results)->kind == ATOM_VAR);
    assert(cetta_prolog_next(p, 32) == PL_DONE);
    cetta_prolog_close(p);
    cetta_prolog_free(p);
    arena_free(&a);
    Atom *open = term_graph_open_compound(&results, kept, policy.constructors);
    assert(open && atom_is_symbol(open->expr.elems[0], "g"));
    assert(atom_is_rational_node(open->expr.elems[1]));
    arena_free(&results);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static uint32_t sample_state = 0x5c217bf1;
static uint32_t sample(void) {
    sample_state = sample_state * 1664525u + 1013904223u;
    return sample_state >> 7;
}

static void check_equations(unsigned trials) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *native =
        cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *oracle = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(native && oracle);
    Arena a;
    arena_init_detached(&a);
    Atom *eq = atom_symbol(&a, "=");
    Atom *occ = atom_symbol(&a, "unify_with_occurs_check");
    Atom *symbols[] = {atom_symbol(&a, "f"), atom_symbol(&a, "g"), atom_symbol(&a, ".")};
    Atom *items[22] = {atom_var_with_id(&a, "U", fresh_var_id()),
                       atom_var_with_id(&a, "U", fresh_var_id()),
                       atom_var_with_id(&a, "V", fresh_var_id()),
                       atom_symbol(&a, "b"),
                       atom_symbol(&a, "[]"),
                       atom_int(&a, 1),
                       atom_float(&a, 1.)};
    Atom *tuple[] = {atom_symbol(&a, "result"), items[0], items[1], items[2]};
    Atom *project = atom_expr(&a, tuple, 4);
    CettaTermConstructors language = {atom_symbol_current_id(items[4]), atom_symbol_current_id(symbols[2]), false};
    ArenaMark mark = arena_mark(&a);
    unsigned answers = 0;
    for (unsigned test = 0; test < trials; test++) {
        arena_reset(&a, mark);
        for (unsigned j = 7; j < 22; j++) {
            Atom *s = symbols[sample() % 3], *u = items[sample() % j], *v = items[sample() % j];
            items[j] = atom_expr3(&a, s, u, v);
        }
        Atom *left[5] = {tuple[0]}, *right[5] = {tuple[0]};
        for (unsigned j = 1; j <= 4; j++) {
            left[j] = items[sample() % 3];
            right[j] = items[sample() % 22];
            if (sample() & 1) {
                Atom *tmp = left[j];
                left[j] = right[j];
                right[j] = tmp;
            }
        }
        Atom *lhs = atom_expr(&a, left, 5), *rhs = atom_expr(&a, right, 5);
        Atom *call = atom_expr3(&a, (test & 1) ? occ : eq, lhs, rhs);
        assert(cetta_prolog_query_atoms(native, call, project) &&
               cetta_prolog_query_atoms(oracle, call, project));
        PlStatus live = cetta_prolog_next(native, -1), reference = cetta_prolog_next(oracle, -1);
        bool agree = live == reference && (live == PL_ANSWER || live == PL_DONE);
        Atom *lv = cetta_prolog_answer_atom(native, &a), *rv = cetta_prolog_answer_atom(oracle, &a);
        if (agree && live == PL_ANSWER) {
            CettaTermMatchPair pair = {lv, rv};
            CettaTermMatch outcome;
            agree = lv && rv &&
                    term_graph_match_compounds(&a, &pair, 1, CETTA_TERM_MATCH_VARIANT, language,
                                               atom_eq, &outcome) == CETTA_TERM_MATCH_OK;
            answers++;
        }
        if (!agree) {
            fprintf(stderr, "trial %u native %d ref %d\n", test, live, reference);
            atom_print(call, stderr);
            fputs("\n", stderr);
            if (lv)
                atom_print(lv, stderr);
            fputs("\n", stderr);
            if (rv)
                atom_print(rv, stderr);
            fputs("\n", stderr);
            abort();
        }
        cetta_prolog_close(native);
        cetta_prolog_close(oracle);
    }
    printf("PASS: %u shared and independent equation observations, %u successes\n", trials,
           answers);
    arena_free(&a);
    cetta_prolog_free(oracle);
    cetta_prolog_free(native);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

/* The independent domain still receives the same query through term
 * transport. Compare each answer before retry, including variable sharing
 * and graph parameters, with a pause after every head or body step. */
static size_t compare_rule(PlSession *p, PlSession *other, Arena *a, Atom *call, Atom *projection) {
    assert(cetta_prolog_query_atoms(p, call, projection));
    assert(cetta_prolog_query_atoms(other, call, projection));
    assert(cetta_prolog_next(p, 0) == PL_PENDING);
    CettaTermConstructors language = {atom_symbol_current_id(atom_symbol(a, "[]")), atom_symbol_current_id(atom_symbol(a, ".")),
                                      false};
    size_t answers = 0;
    for (;;) {
        PlStatus live, ref = cetta_prolog_next(other, -1);
        do
            live = cetta_prolog_next(p, 1);
        while (live == PL_PENDING);
        if (live != ref) {
            atom_print(call, stderr);
            fprintf(stderr, " after %zu answers, status %d versus %d\n", answers, live, ref);
            abort();
        }
        if (live == PL_DONE)
            break;
        assert(live == PL_ANSWER || live == PL_EXCEPTION);
        Atom *left =
            live == PL_ANSWER ? cetta_prolog_answer_atom(p, a) : cetta_prolog_exception_atom(p, a);
        Atom *right = live == PL_ANSWER ? cetta_prolog_answer_atom(other, a)
                                        : cetta_prolog_exception_atom(other, a);
        CettaTermMatchPair pair = {left, right};
        CettaTermMatch outcome;
        if (!left || !right ||
            term_graph_match_compounds(a, &pair, 1, CETTA_TERM_MATCH_VARIANT, language, atom_eq,
                                       &outcome) != CETTA_TERM_MATCH_OK) {
            atom_print(call, stderr);
            if (left)
                atom_print(left, stderr);
            if (right)
                atom_print(right, stderr);
            abort();
        }
        if (live == PL_EXCEPTION)
            break;
        ++answers;
    }
    cetta_prolog_close(other);
    cetta_prolog_close(p);
    return answers;
}
/* Repeated attempts to build and discard a collection must release
 * both its answer owner and every fresh variable that reached it. */
static void check_collection_storage(void) {
    const char *program = "v(a,1). v(a,2). v(b,3). v(b,3). "
                          "repeat_choice. repeat_choice:-repeat_choice. "
                          "toss:-repeat_choice,findall(p(X,Y,T,T),v(X,Y),_). "
                          "take:-repeat_choice,bagof(T,t(T,K),_),K=a. "
                          "t(X,K):-v(K,X). "
                          "spin:-findall(p(X,Y,T,T),v(X,Y),_),spin. "
                          "loop:-setof(X,K^v(K,X),_),loop. ";
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && !cetta_prolog_load(p, NULL, program));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    for (unsigned route = 0; route < 4; ++route) {
        const char *name = ((const char *[]){"toss.", "take.", "spin.", "loop."})[route];
        size_t first = 0, peak = 0, prior = 0, drops = 0;
        size_t rounds = route < 2 ? 30000 : 3500;
        assert(!cetta_prolog_query(p, name));
        for (size_t i = 0; i < rounds; ++i) {
            PlStatus status = cetta_prolog_next(p, route < 2 ? -1 : 31);
            assert(status == (route < 2 ? PL_ANSWER : PL_PENDING));
            if (i % 19u)
                continue;
            CettaContinuationStorage bytes = {0};
            CettaOwnedContinuation held = {0};
            assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
            assert(cetta_owned_continuation_storage(&held, &bytes));
            size_t current = bytes.exclusive_bytes;
            if (current > peak)
                peak = current;
            if (i < rounds / 2 && current > first)
                first = current;
            if (prior > current)
                drops++;
            prior = current;
            assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        }
        assert(drops >= 2 && peak < first * 2);
        cetta_prolog_close(p);
    }
    puts("PASS: collection storage is reclaimed on retry and in tail calls");
    cetta_prolog_free(p);
}

/* One live generator and its pending continuation own each saved
 * answer. Re-executing the producer would repeat its database writes. */
static void check_collection_frames(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *transport = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program =
        ":- dynamic(hit/1). :- dynamic(row/2). row(b,3). row(a,2). row(a,1). row(a,2). "
        "open(f(A),t(A,A,_)). open(f(B),u(B,B,_)). "
        "ring(g(X),X):-X=h(X,Z). ring(g(X),X):-X=h(X,Z). "
        "bags(K,L):-bagof(X,row(K,X),L). sets(K,L):-setof(X,row(K,X),L). "
        "holes(K,L):-bagof(X,open(K,X),L). loops(K,L):-setof(X,ring(K,X),L). "
        "once_group(K,L):-bagof(X,row(K,X),L),!. "
        "project(K,L):-findall(t(X,A,A),row(K,X),L). "
        "nested(K,L):-findall(A-B,bagof(X,row(A,X),B),L),K=ok. "
        "none(K,L):-bagof(X,(row(K,X),fail),L). "
        "effect(K,L):-bagof(X,(row(K,X),assertz(hit(X))),L).";
    assert(p && transport && !cetta_prolog_load(p, NULL, program) &&
           !cetta_prolog_load(transport, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *k = atom_var_with_id(&a, "K", fresh_var_id());
    Atom *l = atom_var_with_id(&a, "L", fresh_var_id());
    Atom *out = atom_expr3(&a, atom_symbol(&a, "answer"), k, l);
    const struct {
        const char *name;
        unsigned count;
    } cases[] = {{"bags", 2},       {"sets", 2},    {"holes", 1},  {"loops", 1},
                 {"once_group", 1}, {"project", 1}, {"nested", 1}, {"none", 0}};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        Atom *call = atom_expr3(&a, atom_symbol(&a, cases[i].name), k, l);
        assert(compare_rule(p, transport, &a, call, out) == cases[i].count);
    }
    one_answer(p, "findall(X,row(_,X),[3,2,1,2]),bagof(X,K^row(K,X),[3,2,1,2]),"
                  "call(setof,X,K^row(K,X),[1,2,3]).");
    one_answer(p, "bagof(X,open(K,X),[t(U,U,V),u(U,U,W)]),K==f(U),V\\==W.");
    one_answer(p, "setof(X,(X=a;X= -0.0;X=0.0;X=3.0;X=1;X=3;X= -1;X=[]),[0.0,3.0,-1,1,3,[],a]).");
    /* Pause between a fact match and capture. Erase a still pending
     * fact, reclaim retired rows and add a new row under that cursor. */
    Atom *probe = atom_symbol(&a, "probe");
    Atom *a1 = atom_expr2(&a, probe, atom_symbol(&a, "a"));
    Atom *b1 = atom_expr2(&a, probe, atom_symbol(&a, "b"));
    Atom *c1 = atom_expr2(&a, probe, atom_symbol(&a, "c"));
    PlClauseRef old;
    assert(cetta_prolog_assert_atom(p, a1, false, NULL));
    assert(cetta_prolog_assert_atom(p, b1, false, &old));
    assert(!cetta_prolog_query(p, "findall(X,probe(X),[a,b])."));
    assert(cetta_prolog_next(p, 2) == PL_PENDING);
    assert(cetta_prolog_erase(p, old));
    for (unsigned i = 0; i < 320; i++) {
        PlClauseRef ref;
        assert(cetta_prolog_assert_atom(p, c1, false, &ref) && cetta_prolog_erase(p, ref));
    }
    assert(cetta_prolog_assert_atom(p, c1, false, NULL));
    assert(cetta_prolog_next(p, 0) == PL_PENDING);
    assert(cetta_prolog_next(p, -1) == PL_ANSWER && cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,probe(X),[a,c]).");
    one_answer(p, "findall(X,(probe(X),atom_length(X,1)),[a,c]).");
    one_answer(p, "findall(X,(probe(X),atom_chars(X,[X])),[a,c]).");
    one_answer(p, "findall(X,(probe(X),atom_concat(X,'',X)),[a,c]).");
    one_answer(p, "findall(A-B,atom_concat(A,B,'aλ'),[''-'aλ',a-'λ','aλ'-'']).");
    one_answer(p, "findall(A,atom_concat(A,A,'λλ'),['λ']).");
    one_answer(p, "findall(X,(probe(X),number_codes(7,[55])),[a,c]).");

    CettaContinuationMachine machine = cetta_prolog_machine(p);
    Atom *bags = atom_expr3(&a, atom_symbol(&a, "bags"), k, l);
    /* Pause at each transition, including the readout of a completed
     * group. Change the database while the first answer is held. */
    assert(cetta_prolog_query_atoms(p, bags, out));
    Atom *first = NULL;
    unsigned pauses = 0, answers = 0;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        assert(state == PL_PENDING || state == PL_ANSWER);
        CettaOwnedContinuation held = {0};
        CettaContinuationStorage bytes = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_owned_continuation_storage(&held, &bytes) && bytes.exclusive_bytes);
        if (state == PL_ANSWER && !answers) {
            Atom *new_row =
                atom_expr3(&a, atom_symbol(&a, "row"), atom_symbol(&a, "c"), atom_int(&a, 4));
            assert(cetta_prolog_assert_atom(p, new_row, true, NULL));
            assert(term_universe_collect(cetta_term_domain_universe(d), NULL));
        }
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        if (state == PL_PENDING) {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            ++pauses;
        } else {
            Atom *value = cetta_prolog_answer_atom(p, &a);
            assert(value && atom_is_symbol(value->expr.elems[1], answers ? "b" : "a"));
            if (!answers)
                first = value;
            ++answers;
        }
    }
    assert(pauses && answers == 2);
    cetta_prolog_close(p);
    one_answer(p, "findall(K,bagof(X,row(K,X),_),[a,b,c]).");
    assert(cetta_prolog_query_atoms(p, bags, out));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    CettaOwnedContinuation canceled = {0};
    assert(cetta_continuation_capture(machine, &canceled) == CETTA_CONTINUATION_READY);
    cetta_owned_continuation_destroy(&canceled);
    assert(cetta_prolog_query_atoms(p, atom_expr3(&a, atom_symbol(&a, "effect"), k, l), out));
    for (unsigned i = 0; i < 3; i++)
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,hit(X),[4,3,2,1,2]).");
    cetta_prolog_free(transport);
    cetta_prolog_free(p);
    assert(first && atom_is_symbol(first->expr.elems[1], "a"));
    assert(atom_eq(first->expr.elems[2]->expr.elems[1], atom_int(&a, 2)));
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: %u collection pauses, groups, identity, cut, cancellation and effects\n", pauses);
}

/* One transition per invocation, even when a private result can be
 * supplied by construction. A second base clause must still retry. */
static void check_constructor_calls(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *other = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program = "walk(s(X),s(Y)):-walk(X,Y). walk(z,done). "
                          "seek(n(A,B,C),n(A,T,C)):-seek(B,T). seek(z,ok). "
                          "left(n(A,B),n(T,B)):-left(A,T). left(z,ok). "
                          "carry(A,[X|Xs],[X|Ys]):-carry(A,Xs,Ys). carry(A,[],A). "
                          "two(s(X),s(Y)):-two(X,Y). two(z,one). two(z,two). "
                          "many(s(X),s(Y)):-many(X,Y). many(s(z),later). many(z,one). "
                          "wild(s(X),s(Y)):-wild(X,Y). wild(_,other). "
                          "same(n(X,X),n(T,X)):-same(X,T). same(z,ok). "
                          "base(s(X),s(Y)):-base(X,Y). base(z,X):-!,X=ok. base(z,other). "
                          "share(s(X),s(Y)):-share(X,Y). share(z,p(A,A)). "
                          ":- dynamic(change/2). change(s(X),s(Y)):-change(X,Y). change(z,old).";
    assert(p && other && !cetta_prolog_load(p, NULL, program) &&
           !cetta_prolog_load(other, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *z = atom_symbol(&a, "z"), *s = atom_symbol(&a, "s");
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    Atom *sz = atom_expr2(&a, s, z), *ssz = atom_expr2(&a, s, sz);
    const struct {
        const char *name;
        size_t answers;
    } cases[] = {{"walk", 1}, {"two", 2}, {"many", 2}, {"wild", 3}, {"base", 1}, {"share", 1}};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++)
        assert(compare_rule(p, other, &a, atom_expr3(&a, atom_symbol(&a, cases[i].name), ssz, x),
                            x) == cases[i].answers);
    one_answer(p, "seek(n(a,n(b,z,c),d),X),X==n(a,n(b,ok,c),d).");
    one_answer(p, "left(n(n(z,a),b),X),X==n(n(ok,a),b).");
    one_answer(p, "carry([c],[a,b],X),X==[a,b,c].");
    one_answer(p, "carry([A],[A,b],Y),Y==[A,b,A],var(A).");
    one_answer(p, "walk(s(s(z)),s(T)),T==s(done).");
    one_answer(p, "\\+ same(n(z,wrong),_),\\+ walk(s(no),_),\\+ walk(s(z),s(wrong)).");
    one_answer(p, "share(s(z),Y),Y=s(p(A,B)),A==B,var(A).");
    Atom *arg = z;
    const unsigned depth = 1024;
    for (unsigned i = 0; i < depth; ++i)
        arg = atom_expr2(&a, s, arg);
    Atom *call = atom_expr3(&a, atom_symbol(&a, "walk"), arg, x);
    assert(cetta_prolog_query_atoms(p, call, x));
    for (unsigned i = 0; i < depth; ++i) {
        assert(cetta_prolog_next(p, 0) == PL_PENDING);
        assert(cetta_prolog_next(p, 1) == PL_PENDING);
    }
    assert(cetta_prolog_next(p, 1) == PL_ANSWER);
    Atom *result = cetta_prolog_answer_atom(p, &a);
    for (unsigned i = 0; i < depth; ++i) {
        assert(result && result->kind == ATOM_EXPR && result->expr.len == 2 &&
               atom_eq(result->expr.elems[0], s));
        result = result->expr.elems[1];
    }
    assert(atom_is_symbol(result, "done") && cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, call, x) && cetta_prolog_next(p, 23) == PL_PENDING);
    cetta_prolog_close(p);
    /* Only the nested call sees the new clause. */
    Atom *change = atom_symbol(&a, "change");
    assert(cetta_prolog_query_atoms(p, atom_expr3(&a, change, ssz, x), x));
    assert(cetta_prolog_next(p, 1) == PL_PENDING);
    Atom *late = atom_symbol(&a, "late");
    assert(cetta_prolog_assert_atom(p, atom_expr3(&a, change, sz, late), true, NULL));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(atom_eq(cetta_prolog_answer_atom(p, &a), atom_expr2(&a, s, late)));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(atom_eq(cetta_prolog_answer_atom(p, &a),
                   atom_expr2(&a, s, atom_expr2(&a, s, atom_symbol(&a, "old")))));
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    arena_free(&a);
    cetta_prolog_free(other);
    cetta_prolog_free(p);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: constructor results, recursive suspension, retries and dynamic updates");
}

/* A handler restores its bindings on a throw, including on retry.
 * No normal return or recovery may extend the protected region. */
static void check_handler_frames(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program = ":- dynamic(seen/1). pick(a). pick(b). pick(c). "
                          "protect(X,Y):-catch((pick(X),(X==b->throw(tag(X));true)),tag(Z),"
                          "(var(X),Y=Z)). "
                          "capture(A,T):-catch((B=old,throw(pair(A,V,V))),pair(X,Y,Z),"
                          "(var(B),var(Y),Y==Z,Y\\==V)), T=out(X,Y,Z). "
                          "rethrow(A,X):-catch(catch(throw(ball(A)),other,fail),ball(Y),X=Y). "
                          "dynamic_call(G,E):-catch(G,E,true). "
                          "escaped(A,B):-catch((K=1,throw(stopped(K))),stopped(N),"
                          " (var(K),A=N)), B is A+1. "
                          "unwind(0,A,A):-!. unwind(N,A,X):-"
                          "catch((Y=changed,throw(ball(N))),ball(K),var(Y)),"
                          "M is N-1,B is A+K,unwind(M,B,X). ";
    assert(p && !cetta_prolog_load(p, NULL, program));
    one_answer(p, "capture(a,out(a,A,B)), A==B, var(A),rethrow(b,b),escaped(1,2).");
    one_answer(p, "capture(f(X),out(f(Y),A,B)), X\\==Y, A==B, var(Y).");
    one_answer(p, "catch((X=broken,throw(t(X,A,A))),t(V,B,C),"
                  "(var(X),V==broken,A\\==B,B==C)).");
    one_answer(p, "A=f(A,U),catch(throw(A),B,true),B=f(B,V),U\\==V,var(V).");
    one_answer(p, "catch(catch(throw(a),a,throw(b)),b,true).");
    one_answer(p, "catch((catch(true,_,fail),throw(outside)),outside,true).");
    one_answer(p, "catch((X=stale,T is 1/0),error(evaluation_error(zero_divisor),_),"
                  "(var(X),var(T))).");
    one_answer(p, "findall(K,catch((pick(K),call(!)),_,fail),[a,b,c]).");
    one_answer(p, "findall(K,catch((pick(K),!),_,fail),[a]).");
    one_answer(p, "dynamic_call(throw(abc),abc).");
    one_answer(p, "atom_codes(A,[97,0,955,128512]),atom_chars(A,[a,Z,'λ','😀']),"
                  "char_code(Z,0),atom_length(A,4),atom_codes(A,[_,0|T]),T==[955,128512].");

    CettaContinuationMachine machine = cetta_prolog_machine(p);
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *pair = atom_expr3(&a, atom_symbol(&a, "pair"), x, y);
    Atom *call = atom_expr3(&a, atom_symbol(&a, "protect"), x, y);
    assert(cetta_prolog_query_atoms(p, call, pair));
    unsigned answers = 0, steps = 0;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        assert(state == PL_PENDING || state == PL_ANSWER);
        assert(++steps < 64);
        CettaOwnedContinuation held = {0};
        CettaContinuationStorage bytes = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_owned_continuation_storage(&held, &bytes) && bytes.exclusive_bytes);
        assert(term_universe_collect(cetta_term_domain_universe(d), NULL));
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        if (state == PL_PENDING) {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            continue;
        }
        Atom *v = cetta_prolog_answer_atom(p, &a);
        assert(v && answers < 2);
        assert(atom_is_symbol(v->expr.elems[answers ? 2 : 1], answers ? "b" : "a"));
        assert(v->expr.elems[answers ? 1 : 2]->kind == ATOM_VAR);
        ++answers;
    }
    assert(answers == 2);
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, call, pair) && cetta_prolog_next(p, 3) == PL_PENDING);
    CettaOwnedContinuation canceled = {0};
    assert(cetta_continuation_capture(machine, &canceled) == CETTA_CONTINUATION_READY);
    cetta_owned_continuation_destroy(&canceled);
    /* Abort a partially filled collection. Effects survive, generator
     * bindings and the partial bag do not. */
    one_answer(p, "catch(findall(X,(pick(X),assertz(seen(X)),"
                  "(X==b->throw(stopped(X));true)),L),stopped(B),"
                  "(var(X),var(L),B==b)),findall(V,seen(V),[a,b]).");
    one_answer(p, "catch((X=a,throw(X)),Z,Z==a).");
    assert(!cetta_prolog_query(
        p, "catch((X=ready,throw(X)),error(resource_error(memory),_),var(X))."));
    assert(cetta_prolog_next(p, 1) == PL_PENDING);
    refuse_unifier = true;
    for (unsigned fuel = 0; refuse_unifier; fuel++) {
        assert(fuel < 8);
        assert(cetta_prolog_next(p, 1) == PL_PENDING);
    }
    assert(cetta_prolog_next(p, 0) == PL_PENDING && cetta_prolog_next(p, -1) == PL_ANSWER);
    cetta_prolog_close(p);
    /* An allocation refusal before publication also returns to this
     * checkpoint. The failed operation must not have written a row. */
    assert(
        !cetta_prolog_query(p, "catch(assertz(seen(bad)),error(resource_error(memory),_),true)."));
    assert(cetta_prolog_next(p, 1) == PL_PENDING);
    refuse_at = 1;
    assert(cetta_prolog_next(p, -1) == PL_ANSWER && !refuse_at);
    cetta_prolog_close(p);
    one_answer(p, "findall(X,seen(X),[a,b]).");
    one_answer(p, "unwind(16000,0,128008000).");
    arena_free(&a);
    cetta_prolog_free(p);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: %u handler steps, retry, fresh balls, cut, cancellation and effects\n", steps);
}

/* Each pause is inside the original rule. Its body and catcher
 * remain live even when the host erases that rule and a rebuild
 * replaces the occurrence index before recovery. */
static void check_retired_handler(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    for (unsigned boundary = 1; boundary < 18; boundary++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(
            p &&
            !cetta_prolog_load(
                p, NULL,
                ":- dynamic(active/2). :- dynamic(aux/1). "
                "active(X,Y):-catch((walk(50),Y=old,atom_chars(name,[n,a,m,e]),throw(ball(kept))),"
                "ball(X),(var(Y),Y=restored)). "
                "walk(0):-!. walk(N):-M is N-1,walk(M)."));
        Arena a;
        arena_init_detached(&a);
        PlClauseView *v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        PlClauseRef original;
        assert(v && cetta_prolog_clause_ref(v, 0, &original));
        cetta_prolog_clauses_free(v);
        Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
             *y = atom_var_with_id(&a, "Y", fresh_var_id());
        Atom *pred = atom_symbol(&a, "active"), *call = atom_expr3(&a, pred, x, y);
        Atom *out = atom_expr3(&a, atom_symbol(&a, "pair"), x, y);
        assert(cetta_prolog_query_atoms(p, call, out));
        assert(cetta_prolog_next(p, boundary) == PL_PENDING);
        CettaOwnedContinuation held = {0};
        CettaContinuationMachine m = cetta_prolog_machine(p);
        assert(cetta_continuation_capture(m, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_prolog_erase(p, original));
        for (unsigned j = 0; j < 320; j++) {
            PlClauseRef tmp;
            assert(cetta_prolog_assert_atom(
                p, atom_expr2(&a, atom_symbol(&a, "aux"), atom_int(&a, j)), false, &tmp));
            assert(cetta_prolog_erase(p, tmp));
        }
        Atom *newrow = atom_expr3(&a, pred, atom_symbol(&a, "new"), atom_symbol(&a, "changed"));
        assert(cetta_prolog_assert_atom(p, newrow, true, NULL));
        assert(term_universe_collect(cetta_term_domain_universe(d), NULL));
        assert(cetta_continuation_restore(m, &held) == CETTA_CONTINUATION_READY);
        PlStatus state;
        do
            state = cetta_prolog_next(p, 3);
        while (state == PL_PENDING);
        assert(state == PL_ANSWER);
        Atom *old = cetta_prolog_answer_atom(p, &a);
        assert(old && atom_is_symbol(old->expr.elems[1], "kept") &&
               atom_is_symbol(old->expr.elems[2], "restored"));
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
        one_answer(p, "active(new,changed).");
        assert(!cetta_prolog_erase(p, original));
        cetta_prolog_free(p);
        arena_free(&a);
    }
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: erased dynamic catcher and 320 intervening edits at 17 suspension points");
}

static size_t action_boundaries(CettaTermDomain *d, const char *query, unsigned answers,
                                bool rollback) {
    size_t boundaries = 0;
    for (unsigned stop = 0; stop < 200; ++stop) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, ":- dynamic(p/1)."));
        assert(!cetta_prolog_query(p, query));
        CettaContinuationMachine machine = cetta_prolog_machine(p);
        unsigned seen = 0;
        bool canceled = false;
        for (size_t step = 0; step < 200; ++step) {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            if (step == stop) {
                PlClauseView *v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
                assert(v);
                bool acquired = space_length64(cetta_prolog_clause_space(v)) > 0;
                cetta_prolog_clauses_free(v);
                CettaOwnedContinuation held = {0};
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                if (stop % 2)
                    cetta_prolog_close(p);
                cetta_owned_continuation_destroy(&held);
                cetta_prolog_close(p);
                v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
                /* A rollback can already be due before its first effect
                 * is visible. Neither kind of action may stop halfway. */
                bool started = acquired || (rollback && space_length64(cetta_prolog_clause_space(v)));
                expect_public(v, started ? "bc" : "");
                cetta_prolog_clauses_free(v);
                ++boundaries;
                canceled = true;
                break;
            }
            PlStatus status = cetta_prolog_next(p, 1);
            if (status == PL_DONE) {
                assert(seen == answers);
                cetta_prolog_close(p);
                PlClauseView *v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
                expect_public(v, "bc");
                cetta_prolog_clauses_free(v);
                break;
            }
            assert(status == PL_PENDING || status == PL_ANSWER);
            seen += status == PL_ANSWER;
            CettaOwnedContinuation held = {0};
            assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
            assert(cetta_prolog_next(p, 1) == PL_PENDING);
            assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        }
        cetta_prolog_free(p);
        if (!canceled)
            return boundaries;
    }
    abort();
}
static size_t cleanup_boundaries(CettaTermDomain *d, const char *query, unsigned answers) {
    return action_boundaries(d, query, answers, false);
}
static void check_pipe_output(CettaTermDomain *d) {
    struct sigaction host, current, action = {.sa_handler = SIG_DFL};
    sigemptyset(&action.sa_mask);
    assert(!sigaction(SIGPIPE, &action, &host));
    sigset_t pipe, previous, pending;
    sigemptyset(&pipe);
    sigaddset(&pipe, SIGPIPE);
    assert(!pthread_sigmask(SIG_BLOCK, &pipe, &previous));
    assert(!sigpending(&pending) && !sigismember(&pending, SIGPIPE));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !pl_swi_libraries(p, "."));
    const char *broken =
        "pipe(In,Out),close(In),catch((writeln(Out,x),flush_output(Out)),"
        "error(io_error(write,_),_),Caught=yes),close(Out,[force(true)]),Caught==yes.";
    one_answer(p, broken);
    assert(!sigpending(&pending) && !sigismember(&pending, SIGPIPE));
    /* A signal already pending for the host must survive the same failure. */
    assert(!pthread_kill(pthread_self(), SIGPIPE));
    one_answer(p, broken);
    assert(!sigpending(&pending) && sigismember(&pending, SIGPIPE));
    int number;
    assert(!sigwait(&pipe, &number) && number == SIGPIPE);
    assert(!pthread_sigmask(SIG_SETMASK, &previous, NULL));
    one_answer(p, broken);
    one_answer(p, "pipe(I,O),writeln(O,hello),close(O),read_string(I,_,\"hello\\n\"),close(I).");
    cetta_prolog_free(p);
    assert(!sigaction(SIGPIPE, NULL, &current) && current.sa_handler == SIG_DFL);
    assert(!sigaction(SIGPIPE, &host, NULL));
    puts("PASS: embedded pipe failures preserve the host's mask, pending signal and disposition");
}

static void check_swi_output(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    check_pipe_output(d);
    size_t n = cleanup_boundaries(d,
                                  "setup_call_cleanup(assertz(p(a),R),"
                                  "with_output_to(atom(ok),(freeze(V,write(V)),V=ok)),"
                                  "(assertz(p(b)),erase(R),assertz(p(c)))).",
                                  1);
    n += cleanup_boundaries(
        d,
        "setup_call_cleanup(assertz(p(a),R),"
        "catch(with_output_to(string(_),(put_attr(V,m,old),write(inside),throw(ball))),"
        "ball,\\+attvar(V)),(assertz(p(b)),erase(R),assertz(p(c)))).",
        1);
    const char *program = "watch:attr_unify_hook(N, X) :- write(N-X). "
                          "walk(0) :- !. walk(K) :- N is K-1,walk(N). "
                          "delayed(N) :- with_output_to(atom(A),"
                          "(write(a),put_attr(V,watch,tag),freeze(X,write(X)),walk(N),"
                          "get_attr(V,watch,tag),V=b,X=c)),A=='atag-bc'.";
    FILE *out = tmpfile();
    assert(out);
    for (size_t request = 1;; ++request) {
        PlSession *p = cetta_prolog_new_in_domain(d, stdin, out, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, program));
        assert(!cetta_prolog_query(p, "delayed(1300)."));
        refuse_at = request;
        PlStatus state = cetta_prolog_next(p, -1);
        bool fired = !refuse_at;
        refuse_at = 0;
        assert(state == PL_ANSWER || (fired && state == PL_EXCEPTION));
        cetta_prolog_close(p);
        one_answer(p, "delayed(2),write(x).");
        assert(ftell(out) == (long)request);
        if (!fired)
            one_answer(p, "delayed(30000).");
        cetta_prolog_free(p);
        if (!fired) {
            assert(request > 1);
            printf(
                "PASS: %zu captured output boundaries and %zu delay and stream growth refusals\n",
                n, request - 1);
            break;
        }
    }
    fclose(out);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_swi_cleanup(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    size_t n = cleanup_boundaries(d,
                                  "setup_call_cleanup(assertz(p(a),R),(X=1;X=2),"
                                  "(assertz(p(b)),erase(R),assertz(p(c)))).",
                                  2);
    n += cleanup_boundaries(d,
                            "catch(setup_call_cleanup(assertz(p(a),R),(X=1;throw(stop)),"
                            "(assertz(p(b)),erase(R),assertz(p(c)))),stop,X=2).",
                            2);
    n += cleanup_boundaries(d,
                            "once(setup_call_cleanup(assertz(p(a),R),repeat,"
                            "(assertz(p(b)),erase(R),assertz(p(c))))).",
                            1);
    n += cleanup_boundaries(d,
                            "setup_call_cleanup(assertz(p(a),R),(true,fail),"
                            "(assertz(p(b)),erase(R),assertz(p(c)),fail)).",
                            0);
    n += cleanup_boundaries(d,
                            "setup_call_cleanup(assertz(p(a),R),true,"
                            "(assertz(p(b)),setup_call_cleanup(true,(true;true),erase(R)),"
                            "assertz(p(c)))).",
                            1);
    n += cleanup_boundaries(d,
                            "setup_call_cleanup(assertz(p(a),R),"
                            "((X=1;X=2) *-> true ; throw(unexpected)),"
                            "(assertz(p(b)),erase(R),assertz(p(c)))).",
                            2);
    n += cleanup_boundaries(d,
                            "setup_call_cleanup(assertz(p(a),R),"
                            "((true;true) *-> fail ; throw(unexpected)),"
                            "(assertz(p(b)),erase(R),assertz(p(c)))).",
                            0);
    /* Closing before rollback commits the branch. Once the first
     * action starts, cancellation must also finish the older action. */
    n += action_boundaries(d,
                           "undo(assertz(p(c))),garbage_collect,"
                           "undo((assertz(p(a),R),garbage_collect,assertz(p(b)),erase(R))),"
                           "garbage_collect,fail.",
                           0, true);
    n += action_boundaries(d,
                           "catch((undo(assertz(p(c))),"
                           "undo((assertz(p(a),R),assertz(p(b)),erase(R),throw(x))),"
                           "fail),x,true).",
                           1, true);
    PlSession *kept = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(kept && !cetta_prolog_load(kept, NULL, ":- dynamic(p/1)."));
    /* Neither alternative can return. The collector still has a named
     * query, including the variable after the choice. */
    assert(!cetta_prolog_query(kept,
        "((X=foo,garbage_collect,nonvar(X),fail);fail),Z=w."));
    assert(cetta_prolog_next(kept, -1) == PL_DONE);
    cetta_prolog_close(kept);
    one_answer(kept, "assertz(p(a),R),undo(erase(R)).");
    one_answer(kept, "p(a).");
    assert(!cetta_prolog_query(kept, "assertz(p(b),R),undo(erase(R))."));
    assert(cetta_prolog_next(kept, -1) == PL_ANSWER);
    assert(cetta_prolog_next(kept, -1) == PL_DONE);
    cetta_prolog_close(kept);
    one_answer(kept, "findall(X,p(X),[a]).");
    cetta_prolog_free(kept);
    FILE *out = tmpfile();
    assert(out);
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, out, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !cetta_prolog_query(p, "call_cleanup(repeat,write(closed))."));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    CettaOwnedContinuation held = {0};
    assert(cetta_continuation_capture(cetta_prolog_machine(p), &held) == CETTA_CONTINUATION_READY);
    cetta_prolog_free(p);
    cetta_owned_continuation_destroy(&held);
    rewind(out);
    char text[32] = {0};
    assert(fread(text, 1, sizeof text, out) == 6 && !strcmp(text, "closed"));
    fclose(out);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: %zu cleanup boundaries, resume, cancellation, discard and session destruction\n",
           n);
}
static const char mutable_program[] =
    ":- dynamic(active/1). "
    "walk(0):-!. walk(N):-M is N-1,walk(M). "
    "bump(0,_) :- !. bump(N,B) :- M is N-1,b_setval(progress,t(N)),"
    "nb_setarg(1,B,t(N)),bump(M,B). "
    "run(N) :- B=box(t(0)),nb_linkval(shared,B),"
    "setup_call_cleanup(assertz(active(yes),R),bump(N,B),erase(R)),b_getval(progress,t(1)). "
    "cycle(X):-X=cycle(X,tail). fresh(box(a)). "
    "one_place:-A=box(X),B=box(X),nb_linkval(first,A),nb_linkval(second,B). ";

/* No budget boundary may expose an intermediate edit. A dropped or
 * exhausted execution releases the mutex as well as the database view. */
static void check_transaction_cancellation(CettaTermDomain *d, PlSession *other) {
    unsigned boundaries = 0;
    for (unsigned stop = 0; stop < 200; ++stop) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, ":- dynamic p/1. p(a). p(b). p(a)."));
        assert(!cetta_prolog_query(p,
                                   "with_mutex(file,transaction((retract(p(a)),setup_call_cleanup("
                                   "asserta(p(c)),(assertz(p(d)),(true;fail)),retract(p(b))),"
                                   "transaction((assertz(p(e)),retract(p(e)))))))."));
        unsigned i = 0;
        bool committed = false;
        for (;; ++i) {
            assert(i < 200);
            PlClauseView *v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
            const Space *rows = cetta_prolog_clause_space(v);
            assert(rows && space_length64(rows) == 3);
            Atom *first = space_get_at64(rows, 0)->expr.elems[1]->expr.elems[1];
            if (!strcmp(atom_name_cstr(first), "c"))
                committed = true;
            expect_public(v, committed ? "cad" : "aba");
            cetta_prolog_clauses_free(v);
            if (i == stop) {
                CettaOwnedContinuation held = {0};
                CettaContinuationMachine machine = cetta_prolog_machine(p);
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                if (stop % 2)
                    cetta_prolog_close(p);
                cetta_owned_continuation_destroy(&held);
                ++boundaries;
                break;
            }
            PlStatus result = cetta_prolog_next(p, 1);
            if (result == PL_ANSWER) {
                committed = true;
                break;
            }
            assert(result == PL_PENDING && cetta_prolog_next(p, 0) == PL_PENDING);
        }
        cetta_prolog_close(p);
        PlClauseView *after = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(after, committed ? "cad" : "aba");
        cetta_prolog_clauses_free(after);
        assert(!cetta_prolog_query(other, "with_mutex(file,true)."));
        assert(cetta_prolog_next(other, 100) == PL_ANSWER);
        cetta_prolog_close(other);
        one_answer(p, committed ? "findall(X,p(X),[c,a,d])." : "findall(X,p(X),[a,b,a]).");
        cetta_prolog_free(p);
        if (i < stop)
            break;
    }
    assert(boundaries > 12 && boundaries < 200);
    printf("PASS: %u transactional cancellation boundaries, no partial publication\n", boundaries);
}
static void check_transaction_recovery(CettaTermDomain *d, PlSession *other) {
    const char *program = ":- dynamic p/1. p(a). p(b). p(a). "
                          "replace(0):-!. "
                          "replace(N):- asserta(p(x),R),assertz(p(y)),erase(R),retract(p(y)),"
                          "assertz(p(box(_,tag(N))),Ref), p(box(k,tag(N))), erase(Ref),"
                          "M is N-1,replace(M). "
                          "apply_changes :- retract(p(a)),transaction((replace(25),retract(p(b)))),"
                          "asserta(p(c)),assertz(p(d)). ";
    for (size_t request = 1;; ++request) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, program));
        PlClauseView *before = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(before, "aba");
        PlClauseRef original;
        assert(cetta_prolog_clause_ref(before, 0, &original));
        assert(!cetta_prolog_query(p, "with_mutex(file,transaction(apply_changes))."));
        refuse_at = request;
        PlStatus state = cetta_prolog_next(p, -1);
        bool refused = !refuse_at;
        refuse_at = 0;
        assert(state == PL_ANSWER || (refused && state == PL_EXCEPTION));
        cetta_prolog_close(p);
        assert(!cetta_prolog_query(other, "with_mutex(file,true)."));
        assert(cetta_prolog_next(other, 100) == PL_ANSWER);
        cetta_prolog_close(other);
        PlClauseView *after = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(after, state == PL_ANSWER ? "cad" : "aba");
        expect_public(before, "aba");
        if (state == PL_EXCEPTION) {
            PlClauseRef fresh;
            assert(cetta_prolog_clause_ref(after, 0, &fresh) && fresh.birth == original.birth);
            one_answer(p, "findall(X,p(X),[a,b,a]),transaction(apply_changes).");
        }
        one_answer(p, "findall(X,p(X),[c,a,d]).");
        cetta_prolog_clauses_free(after);
        cetta_prolog_clauses_free(before);
        cetta_prolog_free(p);
        if (!refused) {
            assert(request > 1);
            printf("PASS: %zu growth refusals in nested transactions and mutex release\n",
                   request - 1);
            break;
        }
    }
}
/* The host can retire the last insertion before any physical Space read.
 * The old reader still sees its clause. Flush must drop the deferred
 * position before a collector is allowed to release the backing store. */
static void check_unindexed_retirement(CettaTermDomain *d) {
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    Arena a;
    arena_init_detached(&a);
    Atom *row = atom_expr2(&a, atom_symbol(&a, "row"), atom_symbol(&a, "same"));
    PlClauseRef old, fresh;
    assert(p && row && cetta_prolog_assert_atom(p, row, false, &old));
    assert(!cetta_prolog_query(p, "transaction(row(same))."));
    while (!p->transactions)
        assert(cetta_prolog_next(p, 1) == PL_PENDING);
    assert(cetta_prolog_erase(p, old));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    cetta_prolog_close(p);
    pl_flush_retired(p);
    assert(!pl_live(p, old.birth));
    one_answer(p, "garbage_collect_clauses.");
    assert(cetta_prolog_assert_atom(p, row, false, &fresh) && fresh.birth != old.birth);
    assert(!cetta_prolog_erase(p, old) && cetta_prolog_erase(p, fresh));
    arena_free(&a);
    cetta_prolog_free(p);
}

/* The application and a paused transaction both edit the same occurrences.
 * A committed view can outlive either participant. */
static void check_transactions(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    Arena tmp;
    arena_init_detached(&tmp);
    Atom *pred = atom_symbol(&tmp, "p");
    FILE *statistics = tmpfile();
    assert(statistics);
    PlSession *other =
        cetta_prolog_new_in_domain(d, stdin, statistics, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(other);
    const char *ends[] = {"true", "fail", "throw(error_from_body)", "true", "true", "true"};
    for (unsigned mode = 0; mode < sizeof(ends) / sizeof(*ends); ++mode) {
        FILE *out = tmpfile();
        assert(out);
        PlSession *p = cetta_prolog_new_in_domain(d, stdin, out, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, ":- dynamic p/1. p(a). p(b). p(a)."));
        PlClauseView *old = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(old, "aba");
        PlClauseRef first, last;
        assert(cetta_prolog_clause_ref(old, 0, &first) && cetta_prolog_clause_ref(old, 2, &last));
        char query[768];
        snprintf(query, sizeof(query),
                 "with_mutex(file,with_mutex(file,transaction(("
                 "retract(p(a)),asserta(p(x),RX),nb_setval(x,RX),assertz(p(y)),assertz((p(w):-!),"
                 "Tmp),write(ready),erase(Tmp),"
                 "findall(K,p(K),Before),Before==[x,b,a,y],retract(p(b)),"
                 "transaction((assertz(p(z)),retract(p(z)))),"
                 "findall(K,p(K),After),After==[x,a,y],nb_setval(checked,yes),%s)))).",
                 ends[mode]);
        assert(!cetta_prolog_query(p, query));
        for (unsigned n = 0; !ftell(out); n++) {
            assert(n < 100 && cetta_prolog_next(p, 1) == PL_PENDING);
        }
        CettaContinuationMachine machine = cetta_prolog_machine(p);
        CettaOwnedContinuation held = {0};
        if (mode != 4)
            assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        one_answer(other, "with_mutex(other,true).");
        assert(!cetta_prolog_query(other, "with_mutex(file,true)."));
        assert(cetta_prolog_next(other, 100) == PL_PENDING &&
               cetta_prolog_next(other, 100) == PL_PENDING);
        PlClauseView *during = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(during, "aba");
        assert(cetta_prolog_datalog_fragment(p, "p", 1));
        assert(cetta_prolog_erase(p, first) && !cetta_prolog_erase(p, first));
        assert(cetta_prolog_erase(p, last));
        PlClauseRef e;
        assert(cetta_prolog_assert_atom(p, atom_expr2(&tmp, pred, atom_symbol(&tmp, "d")), true,
                                        NULL));
        assert(
            cetta_prolog_assert_atom(p, atom_expr2(&tmp, pred, atom_symbol(&tmp, "e")), false, &e));
        PlClauseView *edited = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
        expect_public(edited, "dbe");
        if (mode == 3)
            cetta_owned_continuation_destroy(&held);
        else if (mode == 5) {
            cetta_prolog_free(p);
            p = NULL;
            cetta_owned_continuation_destroy(&held);
        } else {
            if (mode != 4)
                assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
            PlStatus result;
            do {
                result = cetta_prolog_next(p, 1);
            } while (result == PL_PENDING);
            assert(result == (mode == 1 ? PL_DONE : mode == 2 ? PL_EXCEPTION : PL_ANSWER));
            cetta_prolog_close(p);
        }
        assert(cetta_prolog_next(other, 100) == PL_ANSWER);
        cetta_prolog_close(other);
        expect_public(old, "aba");
        expect_public(during, "aba");
        expect_public(edited, "dbe");
        if (p) {
            bool success = mode == 0 || mode == 4;
            PlClauseView *after = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
            expect_public(after, success ? "dxye" : "dbe");
            if (mode != 3)
                one_answer(p, "nb_getval(checked,yes).");
            one_answer(p, success ? "findall(X,p(X),[d,x,y,e]),nb_getval(x,R),clause(p(x),true,R)."
                                  : "findall(X,p(X),[d,b,e]),nb_getval(x,R),\\+erase(R).");
            assert(cetta_prolog_erase(p, e) && !cetta_prolog_erase(p, e));
            cetta_prolog_clauses_free(after);
            cetta_prolog_free(p);
        }
        cetta_prolog_clauses_free(old);
        cetta_prolog_clauses_free(during);
        cetta_prolog_clauses_free(edited);
        fclose(out);
    }
    /* Each round takes one uncontested lock and one that suspends
     * twice before succeeding. A suspended retry is still one wait. */
    one_answer(other, "mutex_statistics.");
    rewind(statistics);
    unsigned locked = 0, collisions = 0;
    char line[256];
    while (fgets(line, sizeof(line), statistics))
        if (sscanf(line, "L_UMUTEX %u %u", &locked, &collisions) == 2)
            break;
    assert(locked == 12 && collisions == 6);
    assert(fseek(statistics, 0, SEEK_END) == 0);
    puts("PASS: committed Space isolation, intervening edits, recursive mutex, resume and discard");
    puts("PASS: 12 acquisitions and 6 collisions across repeated suspension");
    check_transaction_cancellation(d, other);
    check_transaction_recovery(d, other);
    check_unindexed_retirement(d);
    cetta_prolog_free(other);
    fclose(statistics);
    arena_free(&tmp);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_swi_globals(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    assert(p && !cetta_prolog_load(p, NULL, mutable_program));
    /* Accepting an answer commits its branch. Asking for another undoes
     * the assignment even when the last answer had no alternative. */
    one_answer(p, "b_setval(key,accepted).");
    const char *retries[] = {"true", "(true;fail)", "once((true;true))"};
    for (unsigned i = 0; i < sizeof(retries) / sizeof(*retries); ++i) {
        char goal[192];
        snprintf(goal, sizeof(goal),
                 "b_setval(key,next),b_setval(extra,added),nb_setval(saved,kept),%s.", retries[i]);
        assert(!cetta_prolog_query(p, goal));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(cetta_prolog_next(p, 0) == PL_PENDING);
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
        one_answer(p, "b_getval(key,accepted),\\+nb_current(extra,_),nb_getval(saved,kept),"
                      "nb_delete(saved).");
    }
    one_answer(p, "nb_delete(key).");
    /* The order of global names may differ from the order in which the
     * two argument locations were created. Preserve both across queries. */
    one_answer(p, "one_place.");
    one_answer(p, "nb_getval(first,A),nb_getval(second,B),nb_setarg(1,A,first),"
                  "A==box(first),B==box(first).");
    one_answer(p, "nb_getval(second,B),nb_getval(first,A),nb_setarg(1,B,second),"
                  "A==box(first),B==box(second),nb_delete(first),nb_delete(second).");
    one_answer(p, "Box=use([]),nb_linkval(a,Box),nb_linkval(b,Box),nb_setval(c,Box).");
    one_answer(p, "nb_getval(a,X),nb_setarg(1,X,[use(U,U)]),nb_current(b,use([use(V,W)])),"
                  "V==W,V\\==U,nb_getval(c,use([])).");
    one_answer(p, "nb_delete(a),nb_getval(b,use([use(V,W)])),V==W,var(W),\\+nb_current(a,_).");
    assert(!cetta_prolog_query(p, "nb_getval(b,use([use(bound,bound)])),fail."));
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "nb_getval(b,use([use(V,V)])),var(V),nb_delete(b),nb_delete(c).");
    one_answer(p, "cycle(T),nb_setval(c,T).");
    one_answer(p, "nb_getval(c,V),V=cycle(V,tail),cyclic_term(V),nb_delete(c).");
    /* A moved variable inside the stored value still has an undo
     * record. A write through an alias survives that same rollback. */
    one_answer(p, "B=box(old),(nb_setarg(1,B,t(_)),arg(1,B,t(one)),walk(16000),fail;"
                  "B=box(t(V)),var(V)).");
    one_answer(p, "B=box(t(0)),nb_linkval(k,B),b_setval(progress,start),"
                  "(nb_current(k,A),bump(16000,A),fail;B=box(t(1))),"
                  "b_getval(progress,start),nb_delete(k).");
    one_answer(p, "fresh(X),nb_setarg(1,X,b),fresh(Y),X==box(b),Y==box(a).");
    one_answer(p, "B=box(old), (nb_setarg(1,B,t(2)),walk(16000),fail;B==box(t(2))).");
    assert(!cetta_prolog_query(p, "run(60000)."));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    size_t peak = 0, early = 0, drops = 0, previous = 0;
    for (size_t i = 0;; ++i) {
        PlStatus status = cetta_prolog_next(p, 1000);
        if (status == PL_ANSWER)
            break;
        assert(status == PL_PENDING && i < 5000);
        CettaOwnedContinuation held = {0};
        CettaContinuationStorage bytes = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_owned_continuation_storage(&held, &bytes));
        size_t current = bytes.exclusive_bytes;
        if (i < 100 && early < current)
            early = current;
        if (current > peak)
            peak = current;
        if (current < previous)
            ++drops;
        previous = current;
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
    }
    assert(drops >= 3 && peak < 2 * early);
    cetta_prolog_close(p);
    one_answer(p, "nb_getval(shared,box(t(1))),\\+active(_).");
    cetta_prolog_free(p);
    printf("PASS: 60000 mutable updates across %zu storage drops, peak %zu bytes\n", drops, peak);
    for (size_t request = 1;; ++request) {
        p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, mutable_program));
        assert(!cetta_prolog_query(p, "catch(run(3100),error(resource_error(memory),_),true)."));
        refuse_at = request;
        PlStatus state = cetta_prolog_next(p, -1);
        bool refused = !refuse_at;
        refuse_at = 0;
        assert(state == PL_ANSWER || (refused && state == PL_EXCEPTION));
        cetta_prolog_close(p);
        one_answer(p, "\\+active(_),(nb_current(shared,B)->B=box(t(N)),integer(N);true),"
                      "nb_delete(shared),run(2),nb_getval(shared,box(t(1))).");
        cetta_prolog_free(p);
        if (!refused) {
            assert(request > 1);
            printf("PASS: %zu mutable query allocation refusals and session reuse\n", request - 1);
            break;
        }
    }
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_swi_space(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    PlSession *other =
        cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    Arena a;
    arena_init_detached(&a);
    assert(p && other);
    one_answer(p, "X=f(X,U),Y=f(Y,V),cyclic_term(X),X =@= Y, X \\=@= f(Y,Y),"
                  "string(\"λ\"),\"λ\"==\"λ\",\"λ\"\\== 'λ',integer(9223372036854775808).");
    assert(!cetta_prolog_load(p, NULL,
                              ":- dynamic(row/1). :- dynamic(aux/1). "
                              "row(old). row(last). "
                              "walk(0):-!. walk(N):-M is N-1,walk(M)."));
    PlClauseView *v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    PlClauseRef old;
    assert(v && cetta_prolog_clause_ref(v, 0, &old));
    cetta_prolog_clauses_free(v);
    assert(!cetta_prolog_query(
        p, "db_snapshot_scope(S,(walk(100),"
           "findall(X,db_snapshot_call(S,row(X)),[old,last]),"
           "findall(X,db_snapshot_clause(S,row(X),true),[old,last]),"
           "findall(X,row(X),[new,last]))),"
           "catch(db_snapshot_call(S,row(_)),error(existence_error(db_snapshot,S),_),true)."));
    assert(cetta_prolog_next(p, 16) == PL_PENDING);
    CettaOwnedContinuation held = {0};
    CettaContinuationMachine m = cetta_prolog_machine(p);
    assert(cetta_continuation_capture(m, &held) == CETTA_CONTINUATION_READY);
    assert(cetta_prolog_erase(p, old));
    for (unsigned j = 0; j < 320; ++j) {
        PlClauseRef r;
        assert(cetta_prolog_assert_atom(p, atom_expr2(&a, atom_symbol(&a, "aux"), atom_int(&a, j)),
                                        false, &r));
        assert(cetta_prolog_erase(p, r));
    }
    assert(cetta_prolog_assert_atom(
        p, atom_expr2(&a, atom_symbol(&a, "row"), atom_symbol(&a, "new")), true, NULL));
    assert(term_universe_collect(cetta_term_domain_universe(d), NULL));
    assert(cetta_continuation_restore(m, &held) == CETTA_CONTINUATION_READY);
    PlStatus status;
    do
        status = cetta_prolog_next(p, 1);
    while (status == PL_PENDING);
    assert(status == PL_ANSWER && cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);

    /* A reference can escape as a CeTTa value. Only its issuing Space can
     * resolve it, even when both sessions have the same term domain. */
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    Atom *call = atom_expr3(&a, atom_symbol(&a, "assertz"), atom_symbol(&a, "saved"), x);
    assert(cetta_prolog_query_atoms(p, call, x) && cetta_prolog_next(p, -1) == PL_ANSWER);
    Atom *ref = cetta_prolog_answer_atom(p, &a);
    assert(ref && atom_is_structural(ref));
    cetta_prolog_close(p);
    one_answer(other, "assertz(saved).");
    Atom *erase = atom_expr2(&a, atom_symbol(&a, "erase"), ref);
    assert(cetta_prolog_query_atoms(other, erase, ref) && cetta_prolog_next(other, -1) == PL_DONE);
    cetta_prolog_close(other);
    one_answer(other, "saved.");
    assert(cetta_prolog_query_atoms(p, erase, ref) && cetta_prolog_next(p, -1) == PL_ANSWER);
    cetta_prolog_close(p);
    one_answer(p, "\\+ saved.");
    one_answer(p, "assertz(item(a),R),assertz(tag(R)).");
    v = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    assert(v);
    one_answer(p, "tag(R),clause(item(a),true,R),erase(R),\\+erase(R).");
    cetta_prolog_free(other);
    cetta_prolog_free(p);
    cetta_prolog_clauses_free(v);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: native SWI graph tests, suspended snapshots, host edits and scoped references");
}

static void check_stream_frames(void) {
    FILE *out = tmpfile();
    assert(out);
    PlSession *p = cetta_prolog_new(stdin, out, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program =
        "print_one(T):-write(T),writeq(T),put_char('!'),put_code(955),nl. "
        "walk(0):-!. walk(N):-M is N-1,walk(M). "
        "alive:-write(t(P,Q)),walk(16000),write(t(Q,P)),walk(18000),write(t(P,Q)). "
        "saved:-catch((write(begin),X=broken,throw(done)),done,(var(X),write(end))).";
    assert(p && !cetta_prolog_load(p, NULL, program));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    assert(!cetta_prolog_query(p, "atom_concat(A,B,'aλ'),write(A),put_char('/'),write(B),nl."));
    unsigned answers = 0;
    for (unsigned i = 0;; i++) {
        assert(i < 64);
        PlStatus state = cetta_prolog_next(p, 1);
        if (state == PL_DONE)
            break;
        assert(state == PL_PENDING || state == PL_ANSWER);
        answers += state == PL_ANSWER;
        CettaOwnedContinuation held = {0};
        assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        assert(cetta_prolog_next(p, 0) == PL_PENDING);
    }
    assert(answers == 3);
    cetta_prolog_close(p);
    one_answer(p, "print_one(hello),saved,write_term(U,[variable_names(['Alias'=U])]),nl.");
    assert(!cetta_prolog_query(p, "write(keep),write(discarded)."));
    assert(cetta_prolog_next(p, 2) == PL_PENDING);
    CettaOwnedContinuation stopped = {0};
    assert(cetta_continuation_capture(machine, &stopped) == CETTA_CONTINUATION_READY);
    cetta_owned_continuation_destroy(&stopped);
    one_answer(p, "nl,alive,flush_output.");
    cetta_prolog_free(p);
    rewind(out);
    char text[512];
    size_t n = fread(text, 1, sizeof(text) - 1, out);
    assert(!ferror(out) && feof(out));
    fclose(out);
    text[n] = 0;
    const char *prefix = "/aλ\na/λ\naλ/\nhellohello!λ\nbeginendAlias\nkeep\n";
    assert(!strncmp(text, prefix, strlen(prefix)));
    uint64_t ids[6];
    int used = 0;
    assert(sscanf(text + strlen(prefix),
                  "t(_G%" SCNu64 ",_G%" SCNu64 ")t(_G%" SCNu64 ",_G%" SCNu64 ")t(_G%" SCNu64
                  ",_G%" SCNu64 ")%n",
                  &ids[0], &ids[1], &ids[2], &ids[3], &ids[4], &ids[5], &used) == 6);
    assert(used > 0 && strlen(prefix) + (size_t)used == n);
    assert(ids[0] != ids[1] && ids[0] == ids[3] && ids[0] == ids[4] && ids[1] == ids[2] &&
           ids[1] == ids[5]);
    puts("PASS: ordered UTF-8 splits, output, cancellation and names across reclamation");
}

static void check_arithmetic(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *transport = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program =
        "calc(I,X) :- I>0, A is I+1, B is A*2, X is B-1. "
        "zero(I,X) :- A is I+1, B is 6//(I-2), X is A+B. "
        "early(I,X) :- Z is Z+1, X is I+Z. "
        "repeat_local(I,X) :- A is I+1, A is I+2, X is A. "
        "guard(I,X) :- (integer(I), I>0, I\\==2 -> X is I+5 ; X is 9). "
        "divide(I,X) :- (integer(I), 8//I=:=2 -> X is 1 ; X is 0). "
        "binding(I,X) :- (X=I, X>0 -> true ; X is 3). "
        "step(I,X) :- (A=I;A=3), B is A+1, C is B*B, X is C+1. "
        "slots(I,X) :- A is I*2, call(is,X,A+1). "
        "saved(I,X) :- catch(zero(I,X),error(evaluation_error(zero_divisor),_),X=42). "
        "chain(0,S,S) :- !. chain(N,A,S) :- N>0,M is N-1,B is A+N,chain(M,B,S). ";
    assert(p && transport && !cetta_prolog_load(p, NULL, program) &&
           !cetta_prolog_load(transport, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    const struct {
        const char *name;
        int input;
        unsigned steps;
        PlStatus status;
        int result;
    } cases[] = {{"calc", 2, 8, PL_ANSWER, 5},     {"calc", 0, 3, PL_DONE, 0},
                 {"zero", 2, 5, PL_EXCEPTION, 0},  {"zero", 4, 6, PL_ANSWER, 8},
                 {"early", 0, 3, PL_EXCEPTION, 0}, {"repeat_local", 2, 5, PL_DONE, 0},
                 {"guard", 1, 9, PL_ANSWER, 6},    {"guard", 0, 7, PL_ANSWER, 9},
                 {"guard", 2, 8, PL_ANSWER, 9},    {"divide", 0, 5, PL_EXCEPTION, 0},
                 {"divide", 4, 7, PL_ANSWER, 1},   {"binding", 0, 6, PL_ANSWER, 3}};
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    size_t boundaries = 0;
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        Atom *call =
            atom_expr3(&a, atom_symbol(&a, cases[i].name), atom_int(&a, cases[i].input), x);
        assert(compare_rule(p, transport, &a, call, x) == (cases[i].status == PL_ANSWER));
        for (unsigned split = 0; split <= cases[i].steps; ++split) {
            assert(cetta_prolog_query_atoms(p, call, x));
            PlStatus answer = cetta_prolog_next(p, split);
            if (split < cases[i].steps) {
                assert(answer == PL_PENDING);
                CettaOwnedContinuation held = {0};
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
                assert(cetta_prolog_next(p, cases[i].steps - split - 1) == PL_PENDING);
                assert(cetta_prolog_next(p, 0) == PL_PENDING);
                answer = cetta_prolog_next(p, 1);
            }
            assert(answer == cases[i].status);
            if (answer == PL_ANSWER) {
                assert(atom_eq(cetta_prolog_answer_atom(p, &a), atom_int(&a, cases[i].result)));
                assert(cetta_prolog_next(p, 1) == PL_DONE);
            }
            cetta_prolog_close(p);
            ++boundaries;
        }
    }
    Atom *step = atom_expr3(&a, atom_symbol(&a, "step"), atom_int(&a, 1), x);
    assert(cetta_prolog_query_atoms(p, step, x));
    for (int i = 0; i < 2; ++i) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(atom_eq(cetta_prolog_answer_atom(p, &a), atom_int(&a, i ? 17 : 5)));
    }
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    /* One shared expression carried in a clause slot. */
    Atom *plus = atom_symbol(&a, "+"), *value = atom_int(&a, 1);
    for (unsigned i = 0; i < 36; i++)
        value = atom_expr3(&a, plus, value, value);
    Atom *slots = atom_expr3(&a, atom_symbol(&a, "slots"), value, x);
    assert(cetta_prolog_query_atoms(p, slots, x) && cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(atom_eq(cetta_prolog_answer_atom(p, &a), atom_int(&a, (INT64_C(1) << 37) + 1)));
    cetta_prolog_close(p);

    /* Each repeated constructor in this graph doubles its argument.
     * Memoization must distinguish the two parameter assignments. */
    CettaTermGraph *graph = term_graph_new();
    assert(graph);
    uint32_t node = term_graph_add_param(graph, 0u);
    for (unsigned i = 0; i < 32; ++i) {
        uint32_t next = term_graph_add_compound(graph, atom_symbol_current_id(plus), 2u);
        assert(term_graph_set_child(graph, next, 0, node) &&
               term_graph_set_child(graph, next, 1, node));
        node = next;
    }
    assert(term_graph_seal(graph));
    Atom *first = term_graph_node_value(&a, graph, node, (Atom *[]){atom_int(&a, 2)});
    Atom *second = term_graph_node_value(&a, graph, node, (Atom *[]){atom_int(&a, 3)});
    term_graph_release(graph);
    Atom *sum = atom_expr3(&a, plus, first, second);
    Atom *is = atom_expr3(&a, atom_symbol(&a, "is"), x, sum);
    assert(cetta_prolog_query_atoms(p, is, x) && cetta_prolog_next(p, 1) == PL_ANSWER);
    assert(atom_eq(cetta_prolog_answer_atom(p, &a), atom_int(&a, INT64_C(5) << 32)));
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, is, x));
    refuse_unifier = true;
    assert(cetta_prolog_next(p, 1) == PL_EXCEPTION && !refuse_unifier);
    cetta_prolog_close(p);

    one_answer(p, "chain(50000,0,1250025000).");
    assert(!cetta_prolog_load(p, NULL,
                              "app([],L,L). app([X|Xs],Ys,[X|Zs]):-app(Xs,Ys,Zs). "
                              "back([],[]). back([X|Xs],R):-back(Xs,Ys),app(Ys,[X],R). "
                              "numbers(0,[]):-!. numbers(N,[N|Xs]):-M is N-1,numbers(M,Xs)."));
    one_answer(p, "numbers(30,L),back(L,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,"
                  "17,18,19,20,21,22,23,24,25,26,27,28,29,30]).");
    assert(compare_rule(p, transport, &a,
                        atom_expr3(&a, atom_symbol(&a, "saved"), atom_int(&a, 2), x), x) == 1);
    printf("PASS: %zu arithmetic suspension boundaries, clause slots, graph arguments and retry\n",
           boundaries);
    cetta_prolog_free(transport);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_fact_answers(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *source =
        "project(f(k),old). project(f(k),old). project(f(k),_). project(f(k),last). "
        "project(f(z),other). "
        "same(f(a),f(a),k). same(f(a),f(b),k). same(f(a),f(a),k). same(k,k,z). "
        ":- dynamic(change/2). change(k,1).";
    assert(p && !cetta_prolog_load(p, NULL, source));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()), *k = atom_symbol(&a, "k");
    Atom *call =
        atom_expr3(&a, atom_symbol(&a, "project"), atom_expr2(&a, atom_symbol(&a, "f"), k), x);
    assert(cetta_prolog_query_atoms(p, call, x));
    Atom *kept = NULL;
    for (unsigned i = 0; i < 4; i++) {
        assert(cetta_prolog_next(p, 1) == PL_ANSWER);
        Atom *answer = cetta_prolog_answer_atom(p, &a);
        assert(answer);
        if (i == 2)
            assert(answer->kind == ATOM_VAR);
        else
            assert(atom_is_symbol(answer, i == 3 ? "last" : "old"));
        if (!i)
            kept = answer;
    }
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    /* Both occurrences of the projected variable constrain the row.
     * The middle candidate fails and the two proofs remain distinct. */
    assert(!cetta_prolog_query(p, "same(X,X,k)."));
    for (unsigned i = 0; i < 2; ++i) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *ans = cetta_prolog_answer_atom(p, &a);
        Atom *t = ans->expr.elems[1]->expr.elems[2];
        assert(atom_eq(t, atom_expr2(&a, atom_symbol(&a, "f"), atom_symbol(&a, "a"))));
    }
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    /* A fact-only lookup can gain a rule before its first step. */
    assert(!cetta_prolog_query(p, "change(k,X)."));
    assert(cetta_prolog_next(p, 0) == PL_PENDING);
    Atom *head = atom_expr3(&a, atom_symbol(&a, "change"), k, x);
    Atom *sum = atom_expr3(&a, atom_symbol(&a, "+"), atom_int(&a, 20), atom_int(&a, 22));
    Atom *body = atom_expr3(&a, atom_symbol(&a, "is"), x, sum);
    assert(
        cetta_prolog_assert_atom(p, atom_expr3(&a, atom_symbol(&a, ":-"), head, body), true, NULL));
    for (unsigned i = 0; i < 2; ++i) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *ans = cetta_prolog_answer_atom(p, &a);
        assert(atom_eq(ans->expr.elems[1]->expr.elems[2], atom_int(&a, i ? 1 : 42)));
    }
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_free(p);
    assert(atom_is_symbol(kept, "old"));
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: direct fact projections, open retries, repeated variables and a late rule");
}

static void check_term_refusals(const char *query, const char *group) {
    unsigned failures = 0;
    for (size_t n = 1;; n++) {
        PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(p && !cetta_prolog_query(p, query));
        refuse_at = n;
        PlStatus answer = cetta_prolog_next(p, -1);
        bool fired = !refuse_at;
        refuse_at = 0;
        if (answer == PL_EXCEPTION) {
            assert(fired && cetta_prolog_next(p, -1) == PL_EXCEPTION);
            failures++;
        } else
            assert(answer == PL_ANSWER && cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
        one_answer(p, "A=f(A),copy_term(A,B),A==B.");
        cetta_prolog_free(p);
        if (!fired)
            break;
    }
    assert(failures > 0);
    printf("PASS: %u %s storage exceptions and successful session reuse\n", failures, group);
}

/* A refused allocation while a query binds and copies a deep term raises
 * resource_error(memory) or leaves the answer intact, and the session then
 * answers the same query. */
static void check_binding_refusals(void) {
    char query[640] = "X=f(A1)";
    for (int i = 1; i < 40; i++)
        sprintf(query + strlen(query), ",A%d=f(A%d)", i, i + 1);
    strcat(query, ",A40=end,copy_term(X,Y),Y==X.");
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    bool raised = false, fired = true;
    for (size_t n = 1; fired; n++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(p && !cetta_prolog_query(p, query));
        refuse_allocation_at = n;
        PlStatus status = cetta_prolog_next(p, -1);
        fired = !refuse_allocation_at;
        refuse_allocation_at = 0;
        if (status == PL_EXCEPTION) {
            Arena a;
            arena_init_detached(&a);
            Atom *fault = cetta_prolog_exception_atom(p, &a);
            assert(fired && fault &&
                   atom_is_symbol(fault->expr.elems[1]->expr.elems[0], "resource_error") &&
                   atom_is_symbol(fault->expr.elems[1]->expr.elems[1], "memory"));
            arena_free(&a);
            raised = true;
        } else
            assert(status == PL_ANSWER);
        cetta_prolog_close(p);
        one_answer(p, query);
        cetta_prolog_free(p);
    }
    assert(raised);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: refused allocations while binding and copying raise resource_error(memory)");
}

static void check_structured_refusals(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    Arena a, results;
    arena_init_detached(&a);
    arena_init_detached(&results);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id()), *f = atom_symbol(&a, "f");
    Atom *fields[160] = {f, x, y};
    for (size_t i = 3; i < 160; i++)
        fields[i] = atom_var_with_id(&a, "V", fresh_var_id());
    Atom *root = atom_expr(&a, fields, 160), *q = atom_expr3(&a, atom_symbol(&a, "="), x, root);
    unsigned failed[3] = {0};
    CettaNativeMemory *prior = cetta_native_memory_current();
    for (size_t n = 1;; n++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(p);
        refuse_at = n;
        bool started = cetta_prolog_query_atoms(p, q, root);
        if (!started)
            failed[0]++;
        else {
            PlStatus status = cetta_prolog_next(p, 1);
            assert(status == PL_EXCEPTION || status == PL_ANSWER);
            if (status == PL_EXCEPTION)
                failed[1]++;
            else {
                Atom *answer = cetta_prolog_answer_atom(p, &results);
                if (!answer)
                    failed[2]++;
                else
                    assert(atom_is_rational_value(answer));
            }
        }
        bool fired = !refuse_at;
        refuse_at = 0;
        assert(cetta_native_memory_current() == prior);
        cetta_prolog_close(p);
        one_answer(p, "X=ok.");
        cetta_prolog_free(p);
        if (!fired)
            break;
    }
    assert(failed[0] && failed[1] && failed[2]);
    printf("PASS: structured recovery at %u openings, %u advances and %u readouts\n", failed[0],
           failed[1], failed[2]);
    arena_free(&a);
    arena_free(&results);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_term_operations(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *oracle = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && oracle);
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id()),
         *z = atom_var_with_id(&a, "Z", fresh_var_id()), *nil = atom_symbol(&a, "[]"),
         *cons = atom_symbol(&a, "."), *f = atom_symbol(&a, "f"), *comma = atom_symbol(&a, ","),
         *eq = atom_symbol(&a, "="), *out = atom_expr3(&a, f, x, atom_expr3(&a, f, y, z));
    Atom *values[] = {x,
                      y,
                      z,
                      atom_symbol(&a, "a"),
                      nil,
                      atom_int(&a, 0),
                      atom_int(&a, -1),
                      atom_int(&a, 1),
                      atom_int(&a, 2),
                      atom_float(&a, 1.0),
                      atom_expr3(&a, f, x, y),
                      atom_expr3(&a, f, x, x),
                      atom_expr3(&a, cons, x, y),
                      atom_expr3(&a, cons, f, atom_expr3(&a, cons, x, nil))};
    const char *names[] = {"copy_term", "term_variables", "subsumes_term", "=..", "functor",
                           "arg",       "ground",         "acyclic_term"};
    uint32_t seed = sample_state;
    size_t answers = 0;
    ArenaMark mark = arena_mark(&a);
    for (unsigned i = 0; i < 4096; i++) {
        arena_reset(&a, mark);
        const unsigned n = sizeof(values) / sizeof(*values);
        Atom *args[] = {atom_symbol(&a, names[i % 8]), values[sample() % n], values[sample() % n],
                        values[sample() % n]};
        Atom *test = atom_expr(&a, args, i % 8 < 4 ? 3 : i % 8 < 6 ? 4 : 2);
        if (i % 3 == 0)
            test = atom_expr3(&a, comma, atom_expr3(&a, eq, x, atom_expr3(&a, f, x, y)), test);
        if (i % 3 == 1)
            test = atom_expr3(&a, comma, atom_expr3(&a, eq, x, values[sample() % n]), test);
        answers += compare_rule(p, oracle, &a, test, out);
    }
    sample_state = seed;
    printf("PASS: 4096 structural calls, %zu answers including cycles and aliases\n", answers);
    assert(!cetta_prolog_query(p, "(fail,1)."));
    assert(cetta_prolog_next(p, -1) == PL_EXCEPTION);
    cetta_prolog_close(p);
    assert(!cetta_prolog_query(p, "subsumes_term(f(A),f(b))."));
    refuse_match = true;
    assert(cetta_prolog_next(p, 1) == PL_EXCEPTION && !refuse_match);
    cetta_prolog_close(p);
    one_answer(p, "term_variables(f(X,Y,X),[X,Y]).");
    cetta_prolog_free(oracle);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_rules(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *other = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program =
        ":- dynamic(mix/2). mix(a,old). mix(b,ignored). mix(K,K):-K=a. mix(a,new). "
        "pick(a). pick(b). pick(b). "
        "walk(X,Y):-pick(X),!,Y=X. each(X,Y):-pick(X),call(!),Y=X. "
        "alias(f(X),Z):-X=Y,pick(Y),Z=out(X,Y,W,W). "
        "ordered(f(X),Y):-Y @< X. "
        "hidden(X,X):-X=f(X). "
        "caught(X,Y):-catch((pick(X),throw(X)),Z,Y=Z). "
        "linked(X,Y):-catch((Z=W,Z=a),_,fail),X=Z,Y=W. "
        "backedge(X):-catch((A=f(A),A=z),_,fail),X=A. "
        "retained(X):-catch((A=A,A=B,A=a),_,fail),X=B. "
        "restore(X):-catch((A=hello,throw(A)),B,(var(A),X=B)). "
        "uncaught(X,Y):-throw(ball(X,Y)). "
        "bag(X,Y):-findall(K,pick(K),X),Y=ok. "
        "step(0):-!. step(N):-M is N-1,step(M). "
        "keep(f(X),Y):-step(14000),Y=X. keep(g(X),X). "
        "tail(X,Y):-step(14000),Y=X. "
        "rel(X,X):-nonvar(X). rel(f(X,Y),X):-Y=g(X). "
        "rel([U|V],W):-W=out(V,U). rel(g(X,Y),Z):-X\\==Z,Z=f(Y,X). "
        "rel(f(X,X),f(g(X),X)):-pick(X). "
        "rel(f(2,a),q). rel(f(2,a),q). rel(-0.0,zero). rel(1.0,real). rel(1,int). "
        "rel(X,f(Y,Y)):-X==Y. "
        "value(key(A,B),Y):-pick(A),B=t(A),Y=B. "
        "value(key(a,t(a)),literal). value(key(a,t(a)),literal). value(absent,fail). ";
    assert(p && other && !cetta_prolog_load(p, NULL, program) &&
           !cetta_prolog_load(other, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *tuple = atom_expr3(&a, atom_symbol(&a, "both"), x, y);
    const char *names[] = {"walk",   "each",     "alias", "ordered", "hidden",
                           "caught", "uncaught", "bag",   "keep",    "tail"};
    size_t counts[] = {1, 3, 3, 1, 1, 1, 0, 1, 2, 1};
    for (size_t i = 0; i < sizeof(counts) / sizeof(*counts); ++i) {
        Atom *call = atom_expr3(&a, atom_symbol(&a, names[i]), x, y);
        assert(compare_rule(p, other, &a, call, tuple) == counts[i]);
    }
    one_answer(p, "linked(X,Y),X==a,Y==a,\\+ backedge(_),retained(a),restore(hello).");
    Atom *a0 = atom_symbol(&a, "a"), *f = atom_symbol(&a, "f");
    Atom *loop = atom_expr3(&a, atom_symbol(&a, "hidden"), x, atom_expr2(&a, f, x));
    assert(compare_rule(p, other, &a, loop, tuple) == 1);
    Atom *key =
        atom_expr3(&a, atom_symbol(&a, "key"), a0, atom_expr2(&a, atom_symbol(&a, "t"), a0));
    Atom *lookup = atom_expr3(&a, atom_symbol(&a, "value"), key, y);
    assert(compare_rule(p, other, &a, lookup, y) == 3);
    uint32_t previous_seed = sample_state;
    Atom *rel = atom_symbol(&a, "rel");
    Atom *names2[] = {f, atom_symbol(&a, "g"), atom_symbol(&a, ".")};
    Atom *items[] = {x,
                     y,
                     a0,
                     atom_symbol(&a, "[]"),
                     atom_int(&a, 2),
                     atom_int(&a, 1),
                     atom_float(&a, 1),
                     atom_float(&a, 0),
                     NULL,
                     NULL,
                     NULL,
                     NULL,
                     NULL,
                     NULL,
                     NULL,
                     NULL};
    unsigned samples = 4000;
    size_t answers = 0;
    ArenaMark mark = arena_mark(&a);
    for (unsigned i = 0; i < samples; ++i) {
        arena_reset(&a, mark);
        for (unsigned k = 8; k < 16; k++) {
            unsigned left = sample() % k, right = sample() % k;
            items[k] = atom_expr3(&a, names2[sample() % 3], items[left], items[right]);
        }
        Atom *left = items[sample() % 16], *right = items[sample() % 16];
        if (i % 3 == 0)
            left = x;
        if (i % 3 == 1)
            right = y;
        answers += compare_rule(p, other, &a, atom_expr3(&a, rel, left, right), tuple);
    }
    printf("PASS: %u structured mixed-clause calls, %zu ordered answers\n", samples, answers);
    arena_reset(&a, mark);
    sample_state = previous_seed;
    Atom *mix = atom_symbol(&a, "mix"), *call = atom_expr3(&a, mix, a0, x);
    assert(cetta_prolog_query_atoms(p, call, x));
    assert(cetta_prolog_next(p, 1) == PL_ANSWER &&
           atom_is_symbol(cetta_prolog_answer_atom(p, &a), "old"));
    PlClauseView *view = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    PlClauseRef old;
    assert(cetta_prolog_clause_ref(view, 2, &old) && cetta_prolog_erase(p, old));
    cetta_prolog_clauses_free(view);
    assert(
        cetta_prolog_assert_atom(p, atom_expr3(&a, mix, a0, atom_symbol(&a, "front")), true, NULL));
    const char *remaining[] = {"a", "new"};
    for (unsigned i = 0; i < 2; ++i) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), remaining[i]));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    assert(cetta_prolog_query_atoms(p, call, x));
    const char *after[] = {"front", "old", "new"};
    for (unsigned i = 0; i < 3; i++) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(atom_is_symbol(cetta_prolog_answer_atom(p, &a), after[i]));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_free(other);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: structured rule activation, control, frame lifetimes and indexed update views");
}

static void check_nested(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    PlSession *oracle = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program =
        ":- dynamic(entry/1). entry(a). entry(b). entry(b). "
        "edge(a,b). edge(a,d). edge(b,c). "
        "path(X,Y):-edge(X,Y). path(X,Z):-edge(X,Y),path(Y,Z). "
        "pair(X,Y):-path(a,X),path(a,Y). "
        "committed(X,Y):-first(X),edge(a,Y). first(X):-edge(a,X),!. first(fallback). "
        "mux(X,Y):-(edge(a,X)->(Y=left;Y=right);Y=miss). "
        "alternative(X,Y):-((X=wrong,fail)->Y=bad;(X=a;X=b)),edge(X,Y). "
        "open(X,X). passes(X,Y):-open(X,f(X)),Y=f(X). "
        "checked(X,Y):- (unify_with_occurs_check(X,f(X))->Y=bad;Y=safe). "
        "cycle(f(X),X). circular(X,Z):-cycle(X,X),cycle(X,Z). "
        "lookup(X,Y):-entry(X),entry(Y). "
        "types(X,Y):-var(X),X=box(Z),compound(X),callable(X),nonvar(X),var(Z),"
        "Y=1,atomic(Y),integer(Y),number(Y),float(1.0),atom([]). "
        "neq(X,Y):-(X\\=a;var(X)),X=1,Y=1.0,X\\==Y, X\\=Y. "
        "rigid(X,Y):-X=loop(X,Z),X==loop(X,Z),X\\==loop(X,Y),X\\==Y. "
        "listcycle(X,Y):-X=[Y|X],compound(X),X==[Y,Y|X],X\\==[a|X],var(Y). "
        "same(X,Y):-X=[a|X],Y=[a,a|Y],X==Y. "
        "reject(X,Y):-X=loop(X),Y=loop(Y),X\\==Y. "
        "computed(X,Y):- G=edge(X,Y), call(G). "
        "deny(X,Y):- (X=a;X=d), \\+ edge(X,Y), Y=none. "
        "boundary(X,Y):-entry(X),call(!),Y=X. "
        "zero:-entry(a). "
        "guarded(X,Y):-zero, (\\+ (!), X=bad;X=ok),call(true),Y=X. "
        "react(X,Y):-(X=a;X=b),edge(X,Z),assertz(seen(Z)),Y=out(X,Z). "
        "effect(X,Y):- (edge(a,X),assertz(ran(X)),!,Y=X;Y=oops). "
        "decide(X,Y):-(edge(a,X),var(Y)->Y=good;Y=bad). "
        "raise(X,Y):-edge(a,X),catch(throw(packet(X)),packet(Y),true). "
        "during(X,Y):-edge(a,X),once_each(X,Y). once_each(X,Y):-Y=box(X),call(!). "
        "reuse(X,Y):-(X=one,number(X);X=two),Y=X. "
        "drain(0):-!. drain(N):-M is N-1,drain(M). "
        "gc(X,Y):-entry(X),drain(14000),Y=out(X). "
        "cloned(X,Y):- X=g(X,A,B,h(B,A)),arg(4,X,V),term_variables(V,L),L==[B,A],"
        "copy_term(X,Y),X\\==Y,term_variables(Y,[U,W]),A\\==U,B\\==W,U\\==W. "
        "finite_child(X,Y):- X=g(X,f(A)), arg(2,X,Y),acyclic_term(Y),"
        "\\+acyclic_term(X),\\+ground(X),A=a,ground(X),compound(Y). "
        "packet(X,Y):- functor(T,f,2), T=..[f,A,B], var(A),A\\==B, X=..[f,A,B],"
        "Y=..[f,B,A],arg(2,Y,A),X\\==Y. "
        "protected(X,Y):- subsumes_term(g(A,B),g(X,X)),A\\==B, A\\==X, "
        "\\+subsumes_term(g(A,A),g(X,Y)),var(X),var(Y),X\\==Y. "
        "order(X,Y):-T=g(T,A,B,h(B,A)),arg(4,T,Q),copy_term(Q,h(X,Y)),X@<Y. "
        "spine(X,Y):-L=[L], X=..[g,L], X=..Y. "
        "parts(X,Y):-G=edge(X),call(G,Y). "
        "delimit(X,Y):-call((entry(X),call(!))),Y=X. "
        "commit(X,Y):-call((entry(X),!)),Y=X. "
        "retry(X,Y):- (X=f(X),fail; X=ok), (Y=g(Y);Y=b). "
        ":- op(310,fy,probe_op). :- op(320,yfx,probe_op). "
        "operators(X,Y):-current_op(X,Y,probe_op),op(0,fy,probe_op),op(0,yfx,probe_op). "
        "property(X,Y):-current_predicate(entry/X),current_prolog_flag(bounded,Y). "
        "decline(X,Y):- T=[k|T],term_variables(X,T),Y=bad. ";
    assert(p && oracle && !cetta_prolog_load(p, NULL, program) &&
           !cetta_prolog_load(oracle, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *out = atom_expr3(&a, atom_symbol(&a, "out"), x, y);
    struct {
        const char *name;
        unsigned answers;
    } cases[] = {
        {"pair", 9},     {"committed", 2},    {"mux", 2},      {"alternative", 3},
        {"computed", 3}, {"deny", 1},         {"boundary", 3}, {"guarded", 1},
        {"types", 1},    {"neq", 1},          {"rigid", 1},    {"listcycle", 1},
        {"same", 1},     {"reject", 0},       {"passes", 1},   {"checked", 1},
        {"circular", 1}, {"react", 3},        {"effect", 1},   {"decide", 1},
        {"raise", 2},    {"during", 2},       {"reuse", 1},    {"gc", 3},
        {"cloned", 1},   {"finite_child", 1}, {"packet", 1},   {"protected", 1},
        {"order", 1},    {"spine", 1},        {"parts", 3},    {"delimit", 3},
        {"commit", 1},   {"retry", 2},        {"decline", 0},
        {"operators", 2}, {"property", 1}};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        Atom *call = atom_expr3(&a, atom_symbol(&a, cases[i].name), x, y);
        size_t answers = compare_rule(p, oracle, &a, call, out);
        if (answers != cases[i].answers) {
            fprintf(stderr, "unexpected %s: %zu answers\n", cases[i].name, answers);
            abort();
        }
    }
    one_answer(p, "findall(X,seen(X),[b,d,c]),findall(Y,ran(Y),[b]).");
    /* Both refusal sites precede the write. Neither may consume a
     * second clause or publish a partial substitution. */
    for (unsigned i = 0; i < 2; ++i) {
        Atom *call = atom_expr3(&a, atom_symbol(&a, "effect"), x, y);
        assert(cetta_prolog_query_atoms(p, call, out));
        refuse_unifier = i == 0;
        refuse_at = i;
        assert(cetta_prolog_next(p, 32) == PL_EXCEPTION);
        assert(!refuse_unifier && !refuse_at);
        Atom *error = cetta_prolog_exception_atom(p, &a);
        assert(error && atom_is_symbol(error->expr.elems[1]->expr.elems[0], "resource_error"));
        assert(!cetta_prolog_answer_atom(p, &a));
        cetta_prolog_close(p);
        one_answer(p, "findall(Y,ran(Y),[b]).");
    }
    assert(compare_rule(p, oracle, &a, atom_symbol(&a, "zero"), out) == 1);
    Atom *query = atom_expr3(&a, atom_symbol(&a, "lookup"), x, y);
    assert(cetta_prolog_query_atoms(p, query, out));
    /* One transition enters lookup/2, one splits the conjunction, and
     * the first entry/1 invocation captures its generation at step 3. */
    for (unsigned i = 0; i < 3; i++)
        assert(cetta_prolog_next(p, 1) == PL_PENDING);
    CettaOwnedContinuation held = {0};
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
    PlClauseView *view = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    PlClauseRef old;
    assert(cetta_prolog_clause_ref(view, 1, &old) && cetta_prolog_erase(p, old));
    cetta_prolog_clauses_free(view);
    assert(cetta_prolog_assert_atom(
        p, atom_expr2(&a, atom_symbol(&a, "entry"), atom_symbol(&a, "z")), true, NULL));
    assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
    const char *original[] = {"a", "b", "b"}, *current[] = {"z", "a", "b"};
    for (unsigned i = 0; i < 9; i++) {
        PlStatus state;
        do {
            assert(cetta_prolog_next(p, 0) == PL_PENDING);
            state = cetta_prolog_next(p, 1);
            assert(state == PL_PENDING || state == PL_ANSWER);
            assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
            assert(cetta_prolog_next(p, 1) == PL_PENDING);
            assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        } while (state == PL_PENDING);
        Atom *answer = cetta_prolog_answer_atom(p, &a);
        assert(answer && atom_is_symbol(answer->expr.elems[1], original[i / 3]) &&
               atom_is_symbol(answer->expr.elems[2], current[i % 3]));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_free(oracle);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: nested calls, replay-free effects and per-call visibility");
}

/* Repeated tail calls re-enter the predicate. Add a stopping clause
 * while paused and make variable age observable after reclamation. */
static void check_shared_tail(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    assert(p && !cetta_prolog_load(p, NULL,
                                   ":- dynamic(spin/2). spin(X,Y):-spin(Y,X). "
                                   ":- dynamic(carry/2). carry(C,Y):-carry(C,Y). "
                                   "start(X,Y):-C=loop(C,X),carry(C,Y)."));
    CettaContinuationMachine machine = cetta_prolog_machine(p);
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
         *y = atom_var_with_id(&a, "Y", fresh_var_id());
    Atom *project = atom_expr3(&a, atom_symbol(&a, "out"), y, x);
    for (unsigned test = 0; test < 2; test++) {
        const char *entry = test ? "start" : "spin";
        Atom *call = atom_expr3(&a, atom_symbol(&a, entry), x, y);
        assert(cetta_prolog_query_atoms(p, call, project));
        size_t peak = 0, previous = 0, first = 0;
        unsigned reclaims = 0;
        for (unsigned n = 0; n < 40; n++) {
            assert(cetta_prolog_next(p, 1200) == PL_PENDING);
            CettaOwnedContinuation held = {0};
            CettaContinuationStorage bytes = {0};
            assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
            assert(cetta_owned_continuation_storage(&held, &bytes));
            size_t live = bytes.exclusive_bytes;
            if (peak < live)
                peak = live;
            if (n == 19)
                first = peak;
            if (previous > live)
                reclaims++;
            previous = live;
            assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
        }
        assert(reclaims > 1 && peak < first * 2);
        printf("PASS: %s 48000 transitions, %u sampled decreases, peak %zu bytes\n", entry,
               reclaims, peak);
        Atom *left = x;
        if (test) {
            Atom *c = atom_var_with_id(&a, "C", fresh_var_id());
            left = atom_expr3(&a, atom_symbol(&a, "loop"), c, x);
        }
        Atom *head = atom_expr3(&a, atom_symbol(&a, test ? "carry" : "spin"), left, y);
        Atom *seq = atom_symbol(&a, ","), *eq = atom_symbol(&a, "=");
        Atom *results = atom_expr3(&a, seq, atom_expr3(&a, eq, x, atom_symbol(&a, "older")),
                                   atom_expr3(&a, eq, y, atom_symbol(&a, "younger")));
        Atom *ordered = atom_expr3(&a, seq, atom_expr3(&a, atom_symbol(&a, "@<"), x, y), results);
        Atom *body = atom_expr3(&a, seq, atom_symbol(&a, "!"), ordered);
        Atom *rule = atom_expr3(&a, atom_symbol(&a, ":-"), head, body);
        assert(cetta_prolog_assert_atom(p, rule, true, NULL));
        assert(cetta_prolog_next(p, 32) == PL_ANSWER);
        Atom *value = cetta_prolog_answer_atom(p, &a);
        assert(value && atom_is_symbol(value->expr.elems[1], "younger") &&
               atom_is_symbol(value->expr.elems[2], "older"));
        assert(cetta_prolog_next(p, 5) == PL_DONE);
        cetta_prolog_close(p);
    }
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_wide_retries(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const unsigned count = 12000;
    char *program = calloc(1, 256u + count * 16u);
    assert(p && program);
    size_t off = sprintf(program, "emit(X):-row(X). structured(X):-row(I),box(I,X). "
                                  "box(I,pair(I,V)):-V=I. ");
    for (unsigned i = 0; i < count; i++)
        off += sprintf(program + off, "row(%u). ", i);
    assert(!cetta_prolog_load(p, NULL, program));
    free(program);
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    for (unsigned structured = 0; structured < 2; ++structured) {
        Atom *call = atom_expr2(&a, atom_symbol(&a, structured ? "structured" : "emit"), x);
        assert(cetta_prolog_query_atoms(p, call, x));
        CettaContinuationMachine machine = cetta_prolog_machine(p);
        ArenaMark mark = arena_mark(&a);
        size_t initialized = 0, peak = 0;
        for (unsigned i = 0; i < count; i++) {
            assert(cetta_prolog_next(p, structured ? 5 : 2) == PL_ANSWER);
            Atom *v = cetta_prolog_answer_atom(p, &a);
            if (structured) {
                assert(v && v->kind == ATOM_EXPR && v->expr.len == 3 &&
                       atom_is_symbol(v->expr.elems[0], "pair"));
                assert(atom_eq(v->expr.elems[1], v->expr.elems[2]));
                v = v->expr.elems[1];
            }
            assert(v && v->kind == ATOM_GROUNDED && v->ground.gkind == GV_INT &&
                   v->ground.ival == i);
            if (i % 128 == 0) {
                CettaContinuationStorage bytes = {0};
                CettaOwnedContinuation held = {0};
                assert(cetta_continuation_capture(machine, &held) == CETTA_CONTINUATION_READY);
                assert(cetta_owned_continuation_storage(&held, &bytes));
                if (!i)
                    initialized = bytes.exclusive_bytes;
                if (peak < bytes.exclusive_bytes)
                    peak = bytes.exclusive_bytes;
                assert(cetta_continuation_restore(machine, &held) == CETTA_CONTINUATION_READY);
            }
            arena_reset(&a, mark);
        }
        assert(cetta_prolog_next(p, 1) == PL_DONE && peak < initialized * 2);
        printf("PASS: %u %s retries, sampled storage %zu to %zu bytes\n", count,
               structured ? "structured" : "nested", initialized, peak);
        cetta_prolog_close(p);
    }
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
}

static void check_rule_slots(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const unsigned length = 6500;
    char *program = calloc(1, 1024 + length * 24);
    assert(p && program);
    size_t off = sprintf(program,
                         ":- dynamic(edge/2). walk(%u,end). walk(A,X):-edge(A,B),walk(B,X). "
                         "two(A,X):-edge(A,B),edge(B,X). "
                         "paired(a,ok,1). paired(b,no,2). pair(A,K,X):-paired(A,K,B),X=B. "
                         "alias(a,u,u). alias(a,u,v). chk(A,X):-alias(A,B,B),X=B. "
                         "hole(A,B):-var(A),B=yes. "
                         "forward(A,B):-hole(A,B). "
                         "through(A,X):-edge(A,B),integer(B),X=B. ",
                         length);
    for (unsigned i = 0; i < length; i++)
        off += sprintf(program + off, "edge(%u,%u). ", i, i + 1);
    assert(!cetta_prolog_load(p, NULL, program));
    free(program);
    Arena a;
    arena_init_detached(&a);
    one_answer(p, "walk(0,end).");
    one_answer(p, "through(0,1).");
    one_answer(p, "forward(_,yes).");
    one_answer(p, "pair(b,no,2).");
    assert(!cetta_prolog_query(p, "pair(b,ok,2)."));
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    assert(!cetta_prolog_query(p, "chk(a,X)."));
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    /* Slots are unobserved before the first call. A new alternative
     * inserted during that pause must turn the lookup into a choice.
     * Each retry retains the first call's generation, the next call
     * observes the retraction independently. */
    assert(!cetta_prolog_query(p, "two(0,X)."));
    assert(cetta_prolog_next(p, 2) == PL_PENDING);
    Atom *second = atom_expr3(&a, atom_symbol(&a, "edge"), atom_int(&a, 0), atom_int(&a, 8));
    PlClauseRef extra;
    assert(cetta_prolog_assert_atom(p, second, true, &extra));
    assert(cetta_prolog_next(p, 1) == PL_PENDING);
    assert(cetta_prolog_erase(p, extra));
    for (unsigned i = 0; i < 2; i++) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *list = cetta_prolog_answer_atom(p, &a);
        assert(list && list->kind == ATOM_EXPR && list->expr.len == 3);
        Atom *value = list->expr.elems[1]->expr.elems[2];
        assert(value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT &&
               value->ground.ival == (i ? 2 : 9));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: direct rule slots, additional keys, repeated variables and paused insertion");
}

/* The first lookup can supply several fresh outputs from each row.
 * Keep the old alternatives while a host replaces one, then enter an
 * open head and a rule in that same captured order. */
static void check_local_alternatives(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    const char *program = ":- dynamic(row/4). "
                          "row(k,a,b,ok). row(k,skip,skip,other). row(k,b,c,ok). row(k,b,c,ok). "
                          "row(k,X,X,ok). row(k,X,Y,ok):-X=one,Y=two. row(k,last,z,ok). "
                          "row(i,u,v,ok). row(j,u,v,ok). "
                          "read_pair(K,F,R):-row(K,A,B,F),R=pair(A,B). "
                          "committed(K,F,R):-row(K,A,B,F),!,R=pair(A,B). "
                          "converted(K,F,R):-row(K,A,B,F),atom(A),atom_length(A,N),R=pair(N,B). ";
    assert(p && !cetta_prolog_load(p, NULL, program));
    Arena a;
    arena_init_detached(&a);
    Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
    Atom *k = atom_symbol(&a, "k"), *ok = atom_symbol(&a, "ok");
    Atom *goal = atom_expr(&a, (Atom *[]){atom_symbol(&a, "read_pair"), k, ok, x}, 4);
    assert(cetta_prolog_query_atoms(p, goal, x));
    assert(cetta_prolog_next(p, 3) == PL_PENDING);
    PlClauseView *view = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    PlClauseRef old;
    assert(view && cetta_prolog_clause_ref(view, 2, &old) && cetta_prolog_erase(p, old));
    cetta_prolog_clauses_free(view);
    Atom *row[] = {atom_symbol(&a, "row"), k, atom_symbol(&a, "new"), atom_symbol(&a, "z"), ok};
    assert(cetta_prolog_assert_atom(p, atom_expr(&a, row, 5), true, NULL));
    const char *pairs[][2] = {{"a", "b"},   {"b", "c"},     {"b", "c"},
                              {NULL, NULL}, {"one", "two"}, {"last", "z"}};
    for (size_t i = 0; i < sizeof(pairs) / sizeof(*pairs); ++i) {
        PlStatus state;
        do
            state = cetta_prolog_next(p, 1);
        while (state == PL_PENDING);
        assert(state == PL_ANSWER);
        Atom *answer = cetta_prolog_answer_atom(p, &a);
        assert(answer && answer->kind == ATOM_EXPR && answer->expr.len == 3 &&
               atom_is_symbol(answer->expr.elems[0], "pair"));
        Atom *left = answer->expr.elems[1], *right = answer->expr.elems[2];
        if (pairs[i][0])
            assert(atom_is_symbol(left, pairs[i][0]) && atom_is_symbol(right, pairs[i][1]));
        else
            assert(left->kind == ATOM_VAR && right->kind == ATOM_VAR &&
                   var_id_eq(left->var_id, right->var_id));
    }
    assert(cetta_prolog_next(p, 1) == PL_DONE);
    cetta_prolog_close(p);
    one_answer(p, "committed(k,ok,pair(new,z)).");
    assert(!cetta_prolog_query(p, "converted(k,ok,R)."));
    const int lengths[] = {3, 1, 1, 3, 4};
    const char *last[] = {"z", "b", "c", "two", "z"};
    for (unsigned i = 0; i < 5; i++) {
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *list = cetta_prolog_answer_atom(p, &a);
        Atom *answer = list->expr.elems[1]->expr.elems[2];
        Atom *length = answer->expr.elems[1];
        assert(length->kind == ATOM_GROUNDED && length->ground.gkind == GV_INT &&
               length->ground.ival == lengths[i] && atom_is_symbol(answer->expr.elems[2], last[i]));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: fresh output slots across ordered retries, host edits, open clauses and cut");
}

static void check_reader_activation(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO_STRICT);
    assert(p && !cetta_prolog_load(p, NULL,
                                   "edge(a,b). edge(a,d). edge(b,c). "
                                   "path(X,Y):-edge(X,Y). path(X,Z):-edge(X,M),path(M,Z). "
                                   "repeated(X,Y):-path(a,X),Y=out(X,X). "
                                   "mixed(X,Y):-path(a,X),atom_length(X,Y). "
                                   "emit(X,Y):-path(a,X),assertz(used(X)),Y=X. "
                                   "cycle(X,X):-X=f(X). "
                                   "avoid(X):- (X=bad,fail; X=ok). "
                                   "select(X):- (X=bad,integer(X); X=ok)."));
    Arena a;
    arena_init_detached(&a);
    assert(!cetta_prolog_query(p, "repeated(X,Y)."));
    const char *names[] = {"b", "d", "c"};
    for (unsigned i = 0; i < 3; i++) {
        PlStatus state;
        do
            state = cetta_prolog_next(p, 1);
        while (state == PL_PENDING);
        assert(state == PL_ANSWER);
        Atom *list = cetta_prolog_answer_atom(p, &a);
        assert(list && list->kind == ATOM_EXPR && list->expr.len == 3);
        Atom *first = list->expr.elems[1], *second = list->expr.elems[2]->expr.elems[1];
        assert(atom_is_symbol(first->expr.elems[1], "X") &&
               atom_is_symbol(second->expr.elems[1], "Y"));
        assert(atom_is_symbol(first->expr.elems[2], names[i]));
        Atom *out = second->expr.elems[2];
        assert(out->kind == ATOM_EXPR && out->expr.len == 3 &&
               atom_is_symbol(out->expr.elems[0], "out"));
        assert(atom_is_symbol(out->expr.elems[1], names[i]) &&
               atom_is_symbol(out->expr.elems[2], names[i]));
    }
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_close(p);
    for (unsigned i = 0; i < 2; i++) {
        assert(!cetta_prolog_query(p, i ? "emit(X,Y)." : "mixed(X,Y)."));
        for (unsigned j = 0; j < 3; j++) {
            assert(cetta_prolog_next(p, 64) == PL_ANSWER);
            Atom *list = cetta_prolog_answer_atom(p, &a);
            Atom *first = list->expr.elems[1], *second = list->expr.elems[2]->expr.elems[1];
            assert(atom_is_symbol(first->expr.elems[2], names[j]));
            Atom *answer = second->expr.elems[2];
            if (i)
                assert(atom_is_symbol(answer, names[j]));
            else
                assert(answer->kind == ATOM_GROUNDED && answer->ground.gkind == GV_INT &&
                       answer->ground.ival == 1);
        }
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        cetta_prolog_close(p);
    }
    one_answer(p, "findall(V,used(V),[b,d,c]).");
    one_answer(p, "cycle(X,X).");
    one_answer(p, "avoid(X).");
    one_answer(p, "select(X).");
    cetta_prolog_free(p);
    arena_free(&a);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts("PASS: parsed queries give ordered variable readout");
}

/* A generator asserts one row per proof. Each way of asking for its first
 * answer, failing, throwing early or late, halting or canceling the
 * cursor leaves exactly the rows of the proofs reached, in proof order,
 * whether the goal is a once/1 query run with unlimited fuel or one
 * transition at a time, a directive or an initializer. */
static const char generator[] =
    ":- dynamic(row/1). pick(a). pick(b). pick(c). gen(X) :- pick(X), assertz(row(X)).";
static void read_rows(PlSession *p, char *out) {
    PlClauseView *view = cetta_prolog_clauses(p, PL_PUBLIC_CLAUSES);
    const Space *space = view ? cetta_prolog_clause_space(view) : NULL;
    assert(space);
    size_t n = 0;
    for (uint64_t i = 0; i < space_length64(space); i++) {
        Atom *head = space_get_at64(space, i)->expr.elems[1];
        if (head->kind != ATOM_EXPR || head->expr.len != 2 ||
            !atom_is_symbol(head->expr.elems[0], "row"))
            continue;
        assert(n < 7);
        out[n++] = atom_name_cstr(head->expr.elems[1])[0];
    }
    out[n] = 0;
    cetta_prolog_clauses_free(view);
}
static PlSession *generator_session(CettaTermDomain *d, CettaProfileId profile, FILE *sink) {
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, sink, sink, profile);
    assert(p && !cetta_prolog_load(p, NULL, generator));
    return p;
}
typedef struct {
    const char *goal, *rows;
    PlStatus first;
    bool swi;
} FirstAnswer;
static const FirstAnswer first_answers[] = {
    {"gen(X)", "a", PL_ANSWER, false},
    {"gen(_), fail", "abc", PL_DONE, false},
    {"gen(X), throw(t(X))", "a", PL_EXCEPTION, false},
    {"gen(X), (X == b -> throw(t) ; true)", "a", PL_ANSWER, false},
    {"gen(_), halt(4)", "a", PL_HALT, false},
    {"setup_call_cleanup(true, gen(X), throw(c))", "a", PL_EXCEPTION, true},
};
static PlStatus drive(PlSession *p, bool stepped) {
    if (stepped) {
        char none[8];
        assert(cetta_prolog_next(p, 0) == PL_PENDING);
        read_rows(p, none);
        assert(!none[0]);
    }
    PlStatus status;
    unsigned steps = 0;
    while ((status = cetta_prolog_next(p, stepped ? 1 : -1)) == PL_PENDING)
        assert(stepped && ++steps < 10000);
    return status;
}
static void check_first_answers(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    FILE *sink = tmpfile();
    assert(sink);
    const CettaProfileId profiles[] = {CETTA_PROFILE_PROLOG_ISO, CETTA_PROFILE_PROLOG_SWI};
    unsigned checks = 0;
    for (size_t k = 0; k < 2; k++)
        for (size_t i = 0; i < sizeof(first_answers) / sizeof(*first_answers); i++) {
            const FirstAnswer *s = &first_answers[i];
            if (s->swi && profiles[k] != CETTA_PROFILE_PROLOG_SWI)
                continue;
            char text[160], got[8];
            for (unsigned stepped = 0; stepped < 2; stepped++) {
                PlSession *p = generator_session(d, profiles[k], sink);
                snprintf(text, sizeof(text), "once((%s)).", s->goal);
                assert(!cetta_prolog_query(p, text));
                PlStatus status = drive(p, stepped);
                assert(status == s->first);
                /* A first answer leaves no alternative to retry. */
                if (status == PL_ANSWER)
                    assert(cetta_prolog_next(p, -1) == PL_DONE);
                read_rows(p, got);
                assert(!strcmp(got, s->rows));
                cetta_prolog_free(p);
                checks++;
            }
            /* The same goal as a directive and as an initializer. */
            const int statuses[] = {[PL_ANSWER] = 0, [PL_DONE] = 1, [PL_EXCEPTION] = 2,
                                    [PL_HALT] = 4};
            for (unsigned form = 0; form < 2; form++) {
                PlSession *p = generator_session(d, profiles[k], sink);
                snprintf(text, sizeof(text), form ? ":- initialization((%s))." : ":- %s.",
                         s->goal);
                int expected = statuses[s->first];
                /* A failed directive warns and loading continues. */
                if (!form && s->first == PL_DONE)
                    expected = 0;
                assert(cetta_prolog_load(p, NULL, text) == expected);
                read_rows(p, got);
                assert(!strcmp(got, s->rows));
                cetta_prolog_free(p);
                checks++;
            }
        }
    /* Closing the cursor after the first answer of the plain query keeps
     * only that proof's effect, and the session stays usable. */
    for (size_t k = 0; k < 2; k++) {
        PlSession *p = generator_session(d, profiles[k], sink);
        char got[8];
        assert(!cetta_prolog_query(p, "gen(X).") && drive(p, true) == PL_ANSWER);
        cetta_prolog_close(p);
        read_rows(p, got);
        assert(!strcmp(got, "a"));
        one_answer(p, "findall(R,row(R),[a]).");
        cetta_prolog_free(p);
        checks++;
    }
    fclose(sink);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: %u first-answer, failure, exception, halt and cancellation effect checks\n",
           checks);
}

/* Refuse each growth in turn. Each proof allocates a large term after
 * its effect, so refusals fall on both sides of publication.
 * An optional allocation may fail without preventing an exact answer.
 * Otherwise a memory error must leave exactly the observed prefix of
 * effects and a reusable session. */
static void check_effect_refusals(const char *query, const char *full, bool enumerate) {
    static const char program[] = ":- dynamic(row/1). pick(a). pick(b). pick(c). "
                                  "gen(X) :- pick(X), assertz(row(X)), functor(_, f, 4000).";
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    unsigned after_effect = 0, refusals = 0;
    for (size_t n = 1;; n++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
        assert(p && !cetta_prolog_load(p, NULL, program));
        refuse_at = n;
        PlStatus status = PL_EXCEPTION;
        if (!cetta_prolog_query(p, query))
            while ((status = cetta_prolog_next(p, -1)) == PL_ANSWER && enumerate) {
            }
        bool fired = !refuse_at;
        refuse_at = 0;
        char got[8];
        read_rows(p, got);
        assert(!strncmp(got, full, strlen(got)));
        if (status == PL_EXCEPTION) {
            assert(fired);
            Arena a;
            arena_init_detached(&a);
            Atom *fault = cetta_prolog_exception_atom(p, &a);
            assert(fault && atom_is_symbol(fault->expr.elems[1]->expr.elems[0], "resource_error") &&
                   atom_is_symbol(fault->expr.elems[1]->expr.elems[1], "memory"));
            arena_free(&a);
            refusals++;
            after_effect += got[0] != 0;
        } else
            assert(status == (enumerate ? PL_DONE : PL_ANSWER) && !strcmp(got, full));
        cetta_prolog_close(p);
        one_answer(p, "findall(R,row(R),L),atom_length(abc,3).");
        cetta_prolog_free(p);
        if (!fired)
            break;
    }
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    assert(after_effect && refusals > after_effect);
    printf("PASS: %u refusals in %s, %u after an effect, each effect once\n",
           refusals, query, after_effect);
}

/* A query that loads a unit stacks the unit's directives and initializers
 * on its own continuation, ahead of the rest of the query, as SWI-Prolog
 * orders them. Paused after every transition it leaves the rows of an
 * unpaused run in the same order, and the choice made before the load
 * still gives the second answer. The unit loads once. */
static void check_nested_load(void) {
    static const char unit[] = "pick(a). pick(b). :- assertz(row(d1)). "
                               ":- initialization((pick(X), assertz(row(X)))). "
                               ":- initialization(assertz(row(i2))).\n";
    const char *dir = getenv("TMPDIR");
    char path[512], query[640];
    snprintf(path, sizeof(path), "%s/cetta-prolog-unit-XXXXXX", dir && dir[0] ? dir : "/tmp");
    int fd = mkstemp(path);
    assert(fd >= 0 && write(fd, unit, sizeof(unit) - 1) == (ssize_t)(sizeof(unit) - 1));
    close(fd);
    snprintf(query, sizeof(query), "pick2(Y), ensure_loaded('%s'), assertz(row(Y)).", path);
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    for (unsigned stepped = 0; stepped < 2; stepped++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, ":- dynamic(row/1). pick2(x). pick2(y)."));
        assert(!cetta_prolog_query(p, query));
        char got[8];
        assert(drive(p, stepped) == PL_ANSWER);
        read_rows(p, got);
        assert(!strcmp(got, "daix"));
        PlStatus status;
        while ((status = cetta_prolog_next(p, stepped ? 1 : -1)) == PL_PENDING)
            assert(stepped);
        read_rows(p, got);
        assert(status == PL_ANSWER && !strcmp(got, "daixy"));
        while ((status = cetta_prolog_next(p, stepped ? 1 : -1)) == PL_PENDING)
            assert(stepped);
        assert(status == PL_DONE);
        cetta_prolog_free(p);
    }
    /* A unit with a directive and an initializer, loaded by a query and by
     * the body of a clause. */
    static const char pure[] = "pure_mark(a). :- pure_mark(X), X == a. "
                               ":- initialization(pure_mark(_)).\n";
    char quiet[512];
    snprintf(quiet, sizeof(quiet), "%s/cetta-prolog-unit-XXXXXX", dir && dir[0] ? dir : "/tmp");
    fd = mkstemp(quiet);
    assert(fd >= 0 && write(fd, pure, sizeof(pure) - 1) == (ssize_t)(sizeof(pure) - 1));
    close(fd);
    for (unsigned body = 0; body < 2; body++) {
        PlSession *p =
            cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
        assert(p && !cetta_prolog_load(p, NULL, "loader(F) :- ensure_loaded(F)."));
        snprintf(query, sizeof(query), body ? "X = 1, loader('%s'), X == 1." :
                                              "X = 1, ensure_loaded('%s'), X == 1.", quiet);
        assert(!cetta_prolog_query(p, query) && cetta_prolog_next(p, -1) == PL_ANSWER);
        cetta_prolog_free(p);
    }
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    unlink(path);
    unlink(quiet);
    puts("PASS: a query or a clause that loads a unit runs its goals in order, paused or not");
}

/* The text and structured APIs report the same answers in order for the
 * same goal, including once/1 and a compiled once/1 with an outer clause. */
static const char *answer_name(Atom *a) {
    return a->kind == ATOM_SYMBOL ? atom_name_cstr(a) : "?";
}
static void check_structured_entries(void) {
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    static const char program[] =
        "pick(a). pick(b). pick(b). parent(alice,bob). parent(alice,carol). parent(bob,dave). "
        "ancestor(X,Y) :- parent(X,Y). ancestor(X,Y) :- parent(X,Z), ancestor(Z,Y). "
        "alt(X) :- once(pick(X)). alt(z). :- dynamic(seen/1). seen(a). seen(b). "
        "kept(X) :- seen(X).";
    static const struct {
        const char *text, *expected;
    } cases[] = {{"ancestor(alice,X).", "bob carol dave"},
                 {"once(ancestor(alice,X)).", "bob"},
                 {"alt(X).", "a z"},
                 {"once(pick(X)).", "a"},
                 {"kept(X).", "a b"}};
    const CettaProfileId profiles[] = {CETTA_PROFILE_PROLOG_ISO, CETTA_PROFILE_PROLOG_SWI};
    unsigned checks = 0;
    for (size_t k = 0; k < 2; k++) {
        PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, profiles[k]);
        assert(p && !cetta_prolog_load(p, NULL, program));
        Arena a;
        arena_init_detached(&a);
        Atom *x = atom_var_with_id(&a, "X", fresh_var_id());
        Atom *ancestor = atom_expr(&a, (Atom *[]){atom_symbol(&a, "ancestor"),
                                                  atom_symbol(&a, "alice"), x}, 3);
        Atom *pick = atom_expr(&a, (Atom *[]){atom_symbol(&a, "pick"), x}, 2);
        Atom *structured[] = {
            ancestor, atom_expr(&a, (Atom *[]){atom_symbol(&a, "once"), ancestor}, 2),
            atom_expr(&a, (Atom *[]){atom_symbol(&a, "alt"), x}, 2),
            atom_expr(&a, (Atom *[]){atom_symbol(&a, "once"), pick}, 2),
            atom_expr(&a, (Atom *[]){atom_symbol(&a, "kept"), x}, 2)};
        for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
            char text[64] = "", structure[64] = "";
            assert(!cetta_prolog_query(p, cases[i].text));
            while (cetta_prolog_next(p, -1) == PL_ANSWER) {
                Atom *pairs = cetta_prolog_answer_atom(p, &a);
                Atom *value = pairs->expr.elems[1]->expr.elems[2];
                strcat(strcat(text, *text ? " " : ""), answer_name(value));
            }
            cetta_prolog_close(p);
            assert(cetta_prolog_query_atoms(p, structured[i], x));
            while (cetta_prolog_next(p, -1) == PL_ANSWER)
                strcat(strcat(structure, *structure ? " " : ""),
                       answer_name(cetta_prolog_answer_atom(p, &a)));
            cetta_prolog_close(p);
            assert(!strcmp(text, cases[i].expected) && !strcmp(structure, cases[i].expected));
            checks++;
        }
        arena_free(&a);
        cetta_prolog_free(p);
    }
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    printf("PASS: %u goals agree as text and structured queries\n",
           checks);
}

/* All answers of a structured query, a variable shown as an underscore.
 * After every call the host's own names are active again. */
static void expect_answers(PlSession *p, const Atom *goal, const Atom *projection,
                           const char *expected) {
    const SymbolTable *names = g_symbols;
    char out[64] = "";
    Arena a;
    arena_init_detached(&a);
    assert(cetta_prolog_query_atoms(p, goal, projection) && g_symbols == names);
    PlStatus status;
    while ((status = cetta_prolog_next(p, -1)) == PL_ANSWER) {
        Atom *x = cetta_prolog_answer_atom(p, &a);
        strcat(strcat(out, *out ? " " : ""), x->kind == ATOM_VAR ? "_" : answer_name(x));
    }
    assert(status == PL_DONE && g_symbols == names && !strcmp(out, expected));
    cetta_prolog_close(p);
    arena_free(&a);
}
static void expect_refused(PlSession *p, const Atom *goal, const Atom *projection) {
    const SymbolTable *names = g_symbols;
    assert(!cetta_prolog_query_atoms(p, goal, projection) && g_symbols == names);
    one_answer(p, "X=ok.");
}
/* A host's goal can contain itself, share variables with the projection
 * through its cycles and carry the names of another symbol table. It is
 * answered like any other goal, alone or as a part of one. */
static void check_structured_goals(void) {
    static const char program[] =
        ":- dynamic(seen/1). :- assertz(seen(directive)). f(_,done). here.";
    const CettaProfileId profiles[] = {CETTA_PROFILE_PROLOG_ISO, CETTA_PROFILE_PROLOG_SWI};
    size_t refusals = 0;
    for (unsigned k = 0; k < 4; k++) {
        bool swi = k & 1, foreign = k & 2;
        CettaTermDomain *d = cetta_term_domain_new_default(false);
        CettaTermDomainScope scope = {0};
        assert(d && cetta_term_domain_enter(d, &scope));
        PlSession *p = foreign ? cetta_prolog_new(stdin, stdout, stderr, profiles[swi])
                               : cetta_prolog_new_in_domain(d, stdin, stdout, stderr, profiles[swi]);
        assert(p && !cetta_prolog_load(p, NULL, program));
        Arena a, results;
        arena_init_detached(&a);
        arena_init_detached(&results);
        Atom *x = atom_var_with_id(&a, "X", fresh_var_id()),
             *y = atom_var_with_id(&a, "Y", fresh_var_id());
        Atom *equal = atom_symbol(&a, "="), *f = atom_symbol(&a, "f"), *yes = atom_symbol(&a, "true");
        Atom *both = atom_symbol(&a, ","), *either = atom_symbol(&a, ";");
        CettaTermConstructors lists = {atom_symbol_current_id(atom_symbol(&a, "[]")),
                                       atom_symbol_current_id(atom_symbol(&a, swi ? "[|]" : ".")), swi};
        expect_answers(p, atom_expr2(&a, atom_symbol(&a, "seen"), x), x, "directive");

        /* GOAL = f(GOAL, OPEN) */
        Atom *equation = atom_expr3(&a, equal, x, atom_expr3(&a, f, x, y));
        assert(cetta_prolog_query_atoms(p, equation, x));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *goal = cetta_prolog_answer_atom(p, &a);
        cetta_prolog_close(p);
        assert(goal && atom_is_rational_value(goal));
        Atom *open = term_graph_open_compound(&a, goal, lists)->expr.elems[2];
        assert(open->kind == ATOM_VAR);
        expect_answers(p, goal, open, "done");
        expect_answers(p, atom_expr3(&a, both, goal, yes), open, "done");
        expect_answers(p, atom_expr3(&a, both, yes, goal), open, "done");
        expect_answers(p, atom_expr3(&a, either, goal, yes), open, "done _");
        expect_answers(p, atom_expr3(&a, both, atom_expr3(&a, equal, open, atom_symbol(&a, "other")),
                                     atom_expr3(&a, either, goal, yes)), open, "other");

        /* LOOP = (true, LOOP) is no goal, and neither is a goal with it. */
        equation = atom_expr3(&a, equal, x, atom_expr3(&a, both, yes, x));
        assert(cetta_prolog_query_atoms(p, equation, x));
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        Atom *loop = cetta_prolog_answer_atom(p, &a);
        cetta_prolog_close(p);
        expect_refused(p, loop, x);
        expect_refused(p, atom_expr3(&a, both, yes, loop), x);
        expect_refused(p, atom_int(&a, 1), x);
        expect_refused(p, atom_expr3(&a, both, yes, atom_int(&a, 1)), x);
        expect_refused(p, x, x);

        /* A compound without arguments calls the atom in SWI-Prolog. */
        Atom *part = atom_expr3(&a, both, yes, atom_expr(&a, (Atom *[]){atom_symbol(&a, "here")}, 1));
        if (swi)
            expect_answers(p, part, x, "_");
        else
            expect_refused(p, part, x);

        /* A name can contain a zero byte. */
        Atom *zero = atom_symbol_id(&a, symbol_intern_bytes(g_symbols, (const uint8_t *)"a\0b", 3));
        assert(cetta_prolog_assert_atom(p, zero, false, NULL));
        assert(cetta_prolog_assert_atom(p, atom_expr2(&a, zero, yes), false, NULL));
        expect_answers(p, zero, yes, "true");
        expect_answers(p, atom_expr3(&a, both, zero, atom_expr2(&a, zero, x)), x, "true");

        /* Without memory at any point the session stays usable, and the
         * opened query needs nothing of the caller's terms. */
        Atom *query = atom_expr3(&a, both, goal, yes);
        for (size_t n = 1;; n++) {
            const SymbolTable *names = g_symbols;
            refuse_at = n;
            bool started = cetta_prolog_query_atoms(p, query, open), fired = !refuse_at;
            refuse_at = 0;
            assert(started != fired && g_symbols == names);
            cetta_prolog_close(p);
            one_answer(p, "X=ok.");
            if (started)
                break;
            refusals++;
        }
        assert(cetta_prolog_query_atoms(p, query, open));
        arena_free(&a);
        assert(cetta_prolog_next(p, -1) == PL_ANSWER);
        assert(!strcmp(answer_name(cetta_prolog_answer_atom(p, &results)), "done"));
        assert(cetta_prolog_next(p, -1) == PL_DONE);
        arena_free(&results);
        cetta_prolog_free(p);
        cetta_term_domain_leave(&scope);
        cetta_term_domain_release(d);
    }
    assert(refusals);
    printf("PASS: cyclic goals and goals of other symbol tables, %zu refused openings\n", refusals);
}

static int64_t carried(int64_t cost, uint64_t steps) {
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO_STRICT);
    assert(p);
    p->run.lent = cost;
    p->run.steps = steps;
    assert(!cetta_prolog_query(p, "true."));
    assert(p->run.steps == 0);
    int64_t outstanding = p->run.lent;
    assert(cetta_prolog_next(p, -1) == PL_ANSWER);
    assert(cetta_prolog_next(p, -1) == PL_DONE);
    cetta_prolog_free(p);
    return outstanding;
}

static void check_call_cost(void) {
    /* Observe the accounting boundary independently of the current
     * prices. One work step earns a positive amount. A new query
     * neither forgives unpaid work nor charges paid work again. */
    int64_t one = INT64_MAX - carried(INT64_MAX, 1);
    assert(one > 0 && one < INT64_MAX / 4);
    assert(carried(3 * one, 0) == 3 * one);
    assert(carried(3 * one, 2) == one);
    assert(carried(3 * one, 3) == 0);
    assert(carried(3 * one, 4) == 0);
    assert(carried(INT64_MAX, UINT64_MAX) == 0);
    puts("PASS: compilation charges follow the work of consecutive queries");
}

int main(void) {
    check_call_cost();
    assert(!cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_HE_FORMAL));
    PlSession *p = cetta_prolog_new(stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO_STRICT);
    assert(p);
    assert(!cetta_prolog_load(p, NULL,
                              "edge(a,b). edge(b,c). edge(a,d). "
                              "path(X,Y) :- edge(X,Y). path(X,Z) :- edge(X,Y),path(Y,Z). "
                              "first(X) :- edge(X,Y),!. unsafe(X) :- edge(Y,Z). tree(f(a)). "
                              "bad(X) :- first(X). loop :- loop. loop. "));
    assert(cetta_prolog_datalog_fragment(p, "path", 2));
    assert(cetta_prolog_datalog_fragment(p, "loop", 0));
    assert(!cetta_prolog_datalog_fragment(p, "first", 1));
    assert(!cetta_prolog_datalog_fragment(p, "unsafe", 1));
    assert(!cetta_prolog_datalog_fragment(p, "bad", 1));
    assert(!cetta_prolog_datalog_fragment(p, "tree", 1));
    check_resume(p);
    check_constructor_resume();
    check_limited_resume();
    check_tabled_resume();
    check_concurrent_resume();
    check_engine_pulls();
    check_answer_parts();
    check_memory(p);
    size_t updates =
        check_growth_recovery("catch((walk(280),fail),error(resource_error(memory),_),true).");
    size_t collections =
        check_growth_recovery("catch((bag(120),fail),error(resource_error(memory),_),true).");
    size_t numbers = check_growth_recovery(
        "catch((atom_codes('00000000000000000000000000000000000000000000000000000007',C),"
        "number_codes(7,C),fail),error(resource_error(memory),_),true).");
    assert(updates && collections && numbers);
    printf("PASS: char_conversion preserved across %zu numeric reader growth refusals\n", numbers);
    printf("PASS: %zu update and %zu collection growth refusals, session reuse after each\n",
           updates, collections);
    check_components(p);
    check_update_view(p);
    check_atoms(p);
    check_integer_templates();
    check_collection_pages();
    check_domain();
    check_space();
    check_ordered_edits();
    check_published_operation();
    check_direct();
    check_term_refusals("A=f(B),B=g(A,U),copy_term(A,C),term_variables(C,[Z]),"
                        "C=..[f,D],arg(2,D,Z),subsumes_term(f(_),C),Z\\==U.",
                        "structural");
    check_term_refusals("A=2+3,B=A*A,C=B+B,D=C*C,E=D+D,F=E+E,G is F+F,G=:=20000.", "arithmetic");
    check_binding_refusals();
    check_structured_refusals();
    check_structured_goals();
    check_term_operations();
    check_collection_storage();
    check_collection_frames();
    check_handler_frames();
    check_retired_handler();
    check_swi_space();
    check_swi_cleanup();
    check_swi_output();
    check_swi_globals();
    check_transactions();
    check_stream_frames();
    check_term_refusals("findall(A-B,atom_concat(A,B,'aλ'),[''-'aλ',a-'λ','aλ'-'']).",
                        "atom split");
    check_term_refusals("catch((A=f(A,U),throw(packet(A,U))),packet(B,V),(B=f(B,V),var(V))).",
                        "exception");
    check_term_refusals(
        "atom_codes(A,[0,955,97,128512]),atom_chars(A,[Z|T]),char_code(Z,0),atom_length(A,4).",
        "character");
    check_constructor_calls();
    check_term_refusals("findall(f(X,Y,Y),(X=1;X=2;X=3),L),L=[f(1,A,A),f(2,B,B),f(3,C,C)],"
                        "A\\==B,B\\==C.",
                        "findall");
    check_term_refusals("setof(K-X,(K=b,X=f(T,T);K=a,X=2;K=a,X=2),L),L=[a-2,b-f(_,_)] .", "setof");
    check_arithmetic();
    check_fact_answers();
    check_rules();
    check_nested();
    check_shared_tail();
    check_wide_retries();
    check_reader_activation();
    check_first_answers();
    check_nested_load();
    check_structured_entries();
    check_effect_refusals("once(gen(X)).", "a", false);
    check_effect_refusals("gen(X).", "abc", true);
    check_rule_slots();
    check_local_alternatives();
    check_continuations();
    check_graph_transport();
    check_unification();
    check_equations(20000);
    cetta_prolog_free(p);
    puts("PASS: Prolog control, memory recovery, clause spaces, Datalog and cyclic answers");
    return 0;
}
