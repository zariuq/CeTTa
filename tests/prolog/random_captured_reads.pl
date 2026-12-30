% A clause reads its own table while that grows, in the middle of a random body with catchers, limits,
% attributes, waiting goals, assigned arguments and collections. The rest of the body has to do for each
% answer what the same body does if it has that answer there and then.
:- use_module(library(lists)).
:- use_module(library(random)).
:- dynamic token/0, result/1, body/2.
:- table g/1.

m1:attr_unify_hook(A, Other) :- ( get_attr(Other, m1, B) -> put_attr(Other, m1, both(A, B)) ; true ).
m2:attr_unify_hook(_, _).

g(X) :- first(X).
g(_) :- retract(token), body(read, R), assertz(result(R)), fail.
g(0).
g(1).
:- dynamic first/1.

% The bodies of an even seed assign no arguments, and no text here tells that others do.
:- dynamic assigning/1.
run(Seed, Count) :-
    set_random(seed(Seed)), retractall(assigning(_)),
    ( Seed mod 2 =:= 1 -> atom_concat(set, arg, Name), assertz(assigning(Name)) ; true ),
    forall(between(1, Count, N), check(Seed, N)),
    format("PASS: ~w bodies around a captured read, seed ~w~n", [Count, Seed]).

check(Seed, N) :-
    random_between(1, 4, Depth), length(Vars, 4),
    Vars = [_, _, C, D],
    body(Depth, Vars, Y, Read, Body0),
    Case = case(( hosts(Vars, U), C = box(a, U), D = pair(U, C), catch(Body0, ball(_), true) ), Read, Y, seen(Vars, Y)),
    agree(Case, More0, Less0),
    (   More0-Less0 == []-[]
    ->  true
    ;   format("FAIL: seed ~w, body ~w~ntabled(~p)~ndirect(~p)~n", [Seed, N, More0, Less0]),
        smallest(Case, Small), Small = case(Body, Read1, Y1, Seen),
        between(1, 50, _), agree(Small, More, Less), More-Less \== []-[], !,
        Read1 = g(Y1),
        portray_clause(( body :- Body, writeln(Seen) )),
        print(tabled(More)), nl, print(direct(Less)), nl, halt(1)
    ).

% No variable is an argument of a term that is assigned later. Any copy loses such a sharing of cells.
hosts(_, _).

% Whether both ways give the same, and what only one of them gives. An error ends the table, but only
% one of the bodies for its answers.
agree(case(Body, Read, Y, Seen), More, Less) :-
    results(Read-g(Y), Body, Seen, read, Rs),
    results(Read-( Y = 0 ), Body, Seen, 0, R0), results(Read-( Y = 1 ), Body, Seen, 1, R1),
    append(R0, R1, Rs1), msort(Rs, Ms), msort(Rs1, Ms1),
    (   ( Ms =@= Ms1 ; memberchk(raised(_), Ms1) )
    ->  More = [], Less = []
    ;   subtract(Ms, Ms1, More0), subtract(Ms1, Ms, Less0),
        ( More0-Less0 == []-[] -> More = Ms, Less = Ms1 ; More = More0, Less = Less0 )
    ).

% A smallest body that still fails.
smallest(case(Body, Read, Y, Seen), Smallest) :-
    (   smaller(Body, Read, Body1), holds(Body1, Read),
        once(( between(1, 6, _), fails(case(Body1, Read, Y, Seen)) ))
    ->  smallest(case(Body1, Read, Y, Seen), Smallest)
    ;   Smallest = case(Body, Read, Y, Seen)
    ).
fails(Case) :- agree(Case, More, Less), More-Less \== []-[].
holds(Body, Read) :- term_variables(Body, Vs), member(V, Vs), V == Read, !.
smaller(G, Read, _) :- G == Read, !, fail.
smaller(true, _, _) :- !, fail.
smaller(( true, B ), _, B).
smaller(( A, true ), _, A).
smaller(( A, B ), Read, ( A1, B )) :- smaller(A, Read, A1).
smaller(( A, B ), Read, ( A, B1 )) :- !, smaller(B, Read, B1).
smaller(catch(G, B, R), Read, S) :- !, ( S = G ; smaller(G, Read, G1), S = catch(G1, B, R) ; smaller(R, Read, R1), S = catch(G, B, R1) ).
smaller(call_with_inference_limit(G, L, R), Read, S) :- !, ( S = G ; smaller(G, Read, G1), S = call_with_inference_limit(G1, L, R) ).
smaller(call_with_depth_limit(G, L, R), Read, S) :- !, ( S = G ; smaller(G, Read, G1), S = call_with_depth_limit(G1, L, R) ).
smaller(( C -> T ; E ), Read, S) :- holds(T, Read), !, ( S = T ; smaller(T, Read, T1), S = ( C -> T1 ; E ) ).
smaller(( C -> T ; true ), _, ( C, T )).
smaller(_, _, true).

results(Choice, Body, Seen, Kind, Results) :-
    copy_term(Choice-Body-Seen, (X-X)-B-S),
    retractall(body(_, _)), retractall(result(_)), retractall(token), retractall(first(_)),
    assertz(( body(Kind, R) :- B, residue(S, R) )),
    (   Kind == read
    ->  assertz(token), random_member(First, [[], [0], [0,1], [1,0]]),
        forall(member(X1, First), assertz(first(X1))),
        catch(( g(_), fail ; true ), E, assertz(result(raised(E)))), abolish_all_tables
    ;   catch(( body(Kind, R0), assertz(result(R0)), fail ; true ), E, assertz(result(raised(E))))
    ),
    findall(R1, retract(result(R1)), Results).

% A term with what waits for its variables, whose order can be another one.
residue(T, R) :-
    copy_term(T, C, Gs0),
    (   acyclic_term(C-Gs0)
    ->  numbervars(C, 0, N), msort(Gs0, Gs1), numbervars(Gs1, N, _),
        maplist(sides, Gs1, Gs2), msort(Gs2, Gs), R = C-Gs
    ;   R = cyclic
    ).
% Which side of a difference has which term depends on the ages of the variables.
sides(dif(X, Y), dif(Ps)) :- !, ( X = f(_, _), Y = f(_, _) -> X =.. [_|Xs], Y =.. [_|Ys] ; Xs = [X], Ys = [Y] ), maplist(side, Xs, Ys, Ps0), msort(Ps0, Ps).
sides(G, G).
side(X, Y, P) :- msort([X, Y], P).

% body(Depth, Vars, Y, Read, Goal): READ occurs once in GOAL and binds Y.
body(0, Vars, Y, Read, ( A, Read, B )) :- !, steps(Vars, Y, before, A), steps(Vars, Y, after, B).
body(N, Vars, Y, Read, ( A, Scope, B )) :-
    steps(Vars, Y, before, A), N1 is N-1, body(N1, Vars, Y, Read, Inner), steps(Vars, Y, after, B),
    random_member(Kind, [catch, catch, catch, inferences, depth, then, once, plain]),
    scope(Kind, Inner, Vars, Y, Scope).

scope(catch, Inner, Vars, Y, catch(Inner, ball(I), Recovery)) :- random_between(1, 2, I), steps(Vars, Y, caught, Recovery).
scope(inferences, Inner, _, _, call_with_inference_limit(Inner, 100000, _)).
scope(depth, Inner, _, _, call_with_depth_limit(Inner, 1000, _)).
scope(then, Inner, Vars, Y, ( Test -> Inner ; fail )) :- step(test, Vars, Y, Test).
scope(once, Inner, _, _, ( true, Inner )).
scope(plain, Inner, _, _, Inner).

steps(Vars, Y, Where, Goal) :- random_between(0, 3, N), length(Goals, N), maplist(a_step(Vars, Y, Where), Goals), conjunction(Goals, Goal).
conjunction([], true).
conjunction([G|Gs], Goal) :- foldl([X, A, (A, X)]>>true, Gs, G, Goal).

a_step(Vars, Y, Where, Goal) :-
    kinds(Where, Kinds), random_member(Kind, Kinds), step(Kind, Vars, Y, Goal).
kinds(before, [bind, bind, join, attr, attr, unattr, dif, freeze, when, assign, assign, collect, local]).
kinds(after, [bind, join, attr, unattr, dif, freeze, assign, collect, throw, throw, test, look, look]).
kinds(caught, [bind, attr, assign, throw, look, look, test]).

step(bind, Vars, _, V = T) :- random_member(V, Vars), a_term(Vars, T).
step(join, Vars, _, V = W) :- random_member(V, Vars), random_member(W, Vars).
step(attr, Vars, _, ( var(V) -> put_attr(V, M, T) ; true )) :- random_member(V, Vars), random_member(M, [m1, m2]), a_term(Vars, T).
step(unattr, Vars, _, ( var(V) -> del_attr(V, M) ; true )) :- random_member(V, Vars), random_member(M, [m1, m2]).
step(dif, Vars, _, dif(V, T)) :- random_member(V, Vars), a_term(Vars, T).
step(freeze, Vars, _, freeze(V, ( var(W) -> W = frozen ; true ))) :- random_member(V, Vars), random_member(W, Vars).
step(when, Vars, _, when(( nonvar(V), nonvar(W) ), ( var(U) -> U = when ; true ))) :-
    random_member(V, Vars), random_member(W, Vars), random_member(U, Vars).
step(assign, Vars, _, Goal) :-
    random_member(V, Vars), random_between(1, 2, I), a_term(Vars, T),
    (   assigning(Name)
    ->  Assign =.. [Name, I, V, T], Goal = ( nonvar(V), V = box(_, _), acyclic_term(V) -> Assign ; true )
    ;   Goal = true
    ).
step(collect, _, _, garbage_collect).
step(local, Vars, _, ( T = box(1, V), nonvar(T) )) :- random_member(V, Vars).
step(test, Vars, _, ( var(V) ; nonvar(V), V \== a )) :- random_member(V, Vars).
step(throw, _, Y, ( Y == N -> throw(ball(I)) ; true )) :- random_between(0, 1, N), random_between(1, 2, I).
step(look, Vars, _, ( residue(V, R), assertz(result(R)) )) :- random_member(V, Vars).

a_term(Vars, T) :-
    random_member(Kind, [a, b, 1, f, f, box]),
    ( Kind == f -> random_member(V, Vars), T = f(V) ; Kind == box -> random_member(V, Vars), T = box(V, c) ; T = Kind ).
