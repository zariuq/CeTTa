:- use_module(laws).
:- use_module(library(prolog_codewalk)).
:- use_module(library(prolog_metainference)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(library(aggregate)).
:- discontiguous law/3.

/* What the clauses of a program call. */

/* A small program. */
a :- b, ( c(2) -> d ; \+ e ), !.
b :- true, lists:append([], [], _), nowhere:nothing.
c(X) :- X > 1, meta(d), pass(two, X), findall(Y, two(X, Y), _), \+ \+ e.
d.
e :- fail.
two(_, _).
:- meta_predicate meta(0), pass(1, ?).
meta(G) :- call(G).
pass(G, X) :- call(G, X).
closures(L) :- maplist(two(1), L), foldl(three, L, 0, _), exclude(c, L, _).
several :-
    forall(a, b), catch(d, _, e), setof(X, Y^two(X, Y), _), aggregate_all(count, a, _), once(( a, d )).
grammar --> [x], rest, { d }, \+ call(three, 1).
rest --> [].
:- dynamic changing/1.
changing(X) :- c(X).
changing(1).
open(X) :- X, call(X, 1).
recursive(X) :- recursive(X).
missing :- no_such_goal(1), maplist(no_such_closure, []).
three(_, _, _).

/* Not declared. */
all_of(G, L) :- maplist(G, L).
use_all :- all_of(c, [1, 2]).
twice(G) :- once(G), G.
renamed(G) :- H = G, call(H, 1).
both(G) :- call(G), call(G, 1).
known(G, _) :- all_of(G, []).
none(X) :- atom(X).

/* edges(+Options, +Names, -Edges): the calls in the clauses of the predicates Names, sorted. */
:- dynamic edge/2.
note(Callee, Caller, _) :- assertz(edge(Callee, Caller)).
edges(Names, Options, Edges) :-
    findall(R, ( member(N/A, Names), functor(H, N, A), nth_clause(H, _, R) ), Rs),
    retractall(edge(_, _)),
    prolog_walk_code([clauses(Rs), on_edge(note), source(false), infer_meta_predicates(false)|Options]),
    findall(C-N/A, ( edge(C, _:H), functor(H, N, A) ), Edges0), sort(Edges0, Edges).
law(( edges([a/0, b/0, c/1], [trace_reference(_)], L) ), L,
    [[(lists:append([], [], _))-b/0, (nowhere:nothing)-b/0, (user:!)-a/0, (user:b)-a/0, (user:d)-a/0,
     (user:d)-c/1, (user:e)-a/0, (user:e)-c/1, (user:true)-b/0, (user:c(2))-a/0, (user:meta(d))-c/1,
     (user:two(_))-c/1, (user:(_>1))-c/1, (user:pass(two, _))-c/1, (user:two(_, _))-c/1,
     (user:findall(A, two(_, A), _))-c/1]]).
law(( edges([closures/1, several/0], [trace_reference(_)], L),
     findall(N/A-P, ( member((_:G)-P, L), functor(G, N, A) ), Ns) ), Ns,
    [[a/0-several/0, b/0-several/0, d/0-several/0, e/0-several/0, c/1-closures/1, once/1-several/0,
     forall/2-several/0, maplist/2-closures/1, two/2-several/0, two/2-closures/1,
     aggregate_all/3-several/0, catch/3-several/0, exclude/3-closures/1, setof/3-several/0,
     three/3-closures/1, foldl/4-closures/1]]).
law(( edges([grammar/2, changing/1, recursive/1], [trace_reference(_)], L),
     findall(N/A-P, ( member((_:G)-P, L), functor(G, N, A) ), Ns) ), Ns,
    [[d/0-grammar/2, c/1-changing/1, recursive/1-recursive/1, (=)/2-grammar/2, (=)/2-grammar/2,
     rest/2-grammar/2, three/3-grammar/2, call/4-grammar/2]]).

law(( assertz(( lambda(L0) :- maplist([X]>>c(X), L0), foldl([X, A, B]>>three(X, A, B), L0, 0, _),
     maplist(\X^two(X), L0, _) )), edges([lambda/1], [trace_reference(_)], L),
     findall(N/A, ( member((_:G)-_, L), functor(G, N, A) ), Ns) ), Ns,
    [[c/1, maplist/2, (>>)/3, (\)/3, maplist/3, three/3, foldl/4, (>>)/5]]).

from_c(Callee, Context) :-
    Callee == user:e, get_dict(module, Context, user), get_dict(caller, Context, user:c(_)).

/* One predicate, named by the module of the text or by its own. */
law(( member(P, [_:d, user:d, lists:append(_, _, _), _:append(_, _, _), system:(_ > _), d,
     _:two(1, _)]), edges([a/0, b/0, c/1, several/0, closures/1], [trace_reference(P)], L) ), L,
    [[(user:d)-a/0, (user:d)-c/1, (user:d)-several/0], [(user:d)-a/0, (user:d)-c/1, (user:d)-several/0],
     [(lists:append([], [], _))-b/0], [(lists:append([], [], _))-b/0], [(system:(_>1))-c/1], [],
     [(user:two(1, _))-closures/1]]).
law(( edges([a/0, b/0, c/1], [trace_reference(_), walk_meta_predicates(false)], L),
     findall(N/A, ( member((_:G)-_, L), functor(G, N, A) ), Ns) ), Ns,
    [[append/3, nothing/0, !/0, b/0, d/0, e/0, e/0, true/0, c/1, meta/1, (>)/2, pass/2, findall/3]]).
law(( edges([a/0, c/1], [trace_reference(_:e), trace_condition(from_c)], L) ), L, [[(user:e)-c/1]]).

/* Where. */
place(_, _, Location) :- dict_pairs(Location, _, Pairs), findall(K, member(K-_, Pairs), Ks),
    assertz(edge(Ks, _:x)).
law(( member(S, [false, true]), nth_clause(a, 1, R), retractall(edge(_, _)),
     prolog_walk_code([clauses([R]), trace_reference(_:b), on_edge(place), source(S)]),
     findall(K, edge(K, _), L) ), L,
    [[[clause, file, line_count]], [[character_count, clause, file, line_count, line_position]]]).
column(_, _, Location) :- get_dict(line_position, Location, C), assertz(edge(C, _:x)).
law(( nth_clause(a, 1, R), retractall(edge(_, _)),
     prolog_walk_code([clauses([R]), trace_reference(_), on_edge(column)]), findall(K, edge(K, _), L0),
     sort(L0, L) ), L, [[5, 10, 18, 25, 30]]).

/* Arguments that nobody has declared. */
law(( member(N/A, [all_of/2, twice/1, renamed/1, both/1, known/2, none/1, meta/1, no_such/1]),
     functor(H, N, A), ( infer_meta_predicate(H, S) -> true ; S = none ) ), S,
    [all_of(1, ?), twice(0), renamed(1), both(:), known(1, *), none, meta(0), none]).
law(( nth_clause(use_all, 1, R), retractall(edge(_, _)),
     prolog_walk_code([clauses([R]), trace_reference(_), on_edge(note), source(false)]),
     findall(C, edge(C, _), L0), sort(L0, L) ), L, [[user:c(_), user:all_of(c, [1, 2])]]).

/* The clauses of a module. */
law(( findall(N/A, ( prolog_program_clause(R, [module(user)]), clause(H, _, R), strip_module(H, _, P),
     functor(P, N, A), memberchk(N, [a, c, changing, edge]) ), L), sort(0, @>=, L, S) ), S,
    [[edge/2, edge/2, changing/1, changing/1, c/1, a/0]]).

:- initialization(( check_laws(code_walks), halt )).
