% The hook user:exception/3: what a program can still do about a global
% variable or a predicate that does not exist.
:- use_module(laws).
:- discontiguous law/3.
:- multifile user:exception/3.
:- dynamic user:exception/3, asked/2, answer/2.

user:exception(Kind, Name, Action) :- assertz(asked(Kind, Name)), answer(Name, Goal), call(Goal, Name, Action).

% on(Name, Goal, Asked, G): G with Goal as the hook's answer about Name, and
% whether the hook was asked about it.
on(Name, Goal, Asked, G) :-
    retractall(asked(_, _)), retractall(answer(_, _)), assertz(answer(Name, Goal)),
    call(G), ( asked(_, Name) -> Asked = yes ; Asked = no ).
error_of(G, E) :- catch(( G -> E = none ; E = failed ), B, ( B = error(F, _) -> E = F ; E = ball(B) )).

say(Action, _, Action).
nothing(_, _) :- fail.
bound(Value, Name, retry) :- nb_setval(Name, Value).
for_now(Value, Name, retry) :- b_setval(Name, Value).
twice(Name, Action) :- ( Action = fail ; nb_setval(Name, 1), Action = retry ).
stop(_, _) :- throw(stopped).
defined(Clauses, _, retry) :- forall(member(C, Clauses), assertz(C)).
keep(_, _).

% A global variable that is not there. Its maker is asked, and then the
% variable is looked up again.
law(on(a1, bound(7), N, nb_getval(a1, X)), X-N, [7-yes]).
law(on(a2, bound(f(_)), N, b_getval(a2, X)), X-N, [f(_)-yes]).
law(on(a3, bound(7), N, nb_current(a3, X)), X-N, [7-yes]).
law(on(a4, bound(7), N, error_of(nb_getval(a4, 8), E)), E-N, [failed-yes]).
law((on(a5, for_now(1), _, nb_getval(a5, X)), nb_getval(a5, Y)), X-Y, [1-1]).
% The other answers.
law(on(b1, say(retry), N, error_of(nb_getval(b1, _), E)), E-N, [existence_error(variable, b1)-yes]).
law(on(b2, say(error), N, error_of(nb_getval(b2, _), E)), E-N, [existence_error(variable, b2)-yes]).
law(on(b3, say(other), N, error_of(b_getval(b3, _), E)), E-N, [existence_error(variable, b3)-yes]).
law(on(b4, nothing, N, error_of(b_getval(b4, _), E)), E-N, [existence_error(variable, b4)-yes]).
law(on(b5, say(fail), N, error_of(nb_getval(b5, _), E)), E-N, [failed-yes]).
law(on(b6, say(fail), N, error_of(b_getval(b6, _), E)), E-N, [failed-yes]).
law(on(b7, keep, N, error_of(nb_getval(b7, _), E)), E-N, [instantiation_error-yes]).
law(on(b8, stop, N, error_of(nb_getval(b8, _), E)), E-N, [ball(stopped)-yes]).
law(on(b9, twice, N, error_of(nb_getval(b9, _), E)), E-N, [failed-yes]).
law(on(c1, say(error), N, error_of(nb_current(c1, _), E)), E-N, [failed-yes]).
law(on(c2, say(fail), N, error_of(nb_current(c2, _), E)), E-N, [failed-yes]).
law(on(c3, nothing, N, error_of(nb_current(c3, _), E)), E-N, [failed-yes]).
law(on(c4, keep, N, error_of(nb_current(c4, _), E)), E-N, [instantiation_error-yes]).
law(on(c5, stop, N, error_of(nb_current(c5, _), E)), E-N, [ball(stopped)-yes]).
law((on(d1, nothing, _, error_of(nb_getval(d1, _), _)), nb_setval(d1, 3), nb_getval(d1, X)), X, [3]).
% A name that is there, or is no name.
law((nb_setval(e1, 1), on(e1, bound(2), N, nb_getval(e1, X))), X-N, [1-no]).
law(on(_, bound(2), N, error_of(nb_getval(_, _), E)), E-N, [instantiation_error-no]).
law(on(_, bound(2), N, error_of(nb_getval(1, _), E)), E-N, [type_error(atom, 1)-no]).
law(on(e2, bound(2), N, findall(K, ( nb_current(K, _), K == e2 ), L)), L-N, [[]-no]).

% A predicate that nobody has defined.
law(on(p1/1, defined([p1(1), p1(2)]), N, findall(X, p1(X), L)), L-N, [[1, 2]-yes]).
law(on(elsewhere:p2/0, defined([elsewhere:p2]), N, elsewhere:p2), N, [yes]).
law((on(p3/2, defined([p3(1, 2)]), N, call(p3, 1, X)), on(p3/2, stop, M, p3(_, _))), X-N-M, [2-yes-no]).
law(on(p4/0, defined([(p4 :- fail)]), N, \+ p4), N, [yes]).
law(on(p5/0, say(error), N, error_of(p5, E)), E-N, [existence_error(procedure, p5/0)-yes]).
law(on(p6/0, say(fail), N, error_of(p6, E)), E-N, [existence_error(procedure, p6/0)-yes]).
law(on(p7/0, nothing, N, error_of(p7, E)), E-N, [existence_error(procedure, p7/0)-yes]).
law(on(p8/0, keep, N, error_of(p8, E)), E-N, [existence_error(procedure, p8/0)-yes]).
law(on(p9/0, stop, N, error_of(p9, E)), E-N, [ball(stopped)-yes]).
law(on(elsewhere:q2/1, nothing, N, error_of(elsewhere:q2(_), E)), E-N, [existence_error(procedure, elsewhere:q2/1)-yes]).
law(on(q3/0, defined([q3]), N, findall(x, ( member(_, [1, 2]), q3 ), L)), L-N, [[x, x]-yes]).
law(on(q4/0, stop, N, ( \+ current_predicate(q4/0), \+ clause(q4, _), \+ retract(q4) )), N, [no]).
% The program is asked before a library is searched.
law(on(partition/4, defined([partition(_, _, own, own)]), N, partition(true, [1, 2], A, B)), A-B-N, [own-own-yes]).
law(on(pairs_keys/2, nothing, N, pairs_keys([a-1], L)), L-N, [[a]-yes]).
law(on(pairs_values/2, stop, N, error_of(pairs_values([a-1], _), E)), E-N, [ball(stopped)-yes]).
% Only if it does not answer is the library searched.
law(on(max_assoc/3, say(error), N, error_of(max_assoc(t, _, _), E)), E-N, [existence_error(procedure, max_assoc/3)-yes]).
law(on(min_assoc/3, say(fail), N, error_of(min_assoc(t, _, _), E)), E-N, [existence_error(procedure, min_assoc/3)-yes]).
law(on(empty_assoc/1, say(other), N, error_of(empty_assoc(_), E)), E-N, [existence_error(procedure, empty_assoc/1)-yes]).
law(on(assoc_to_list/2, keep, N, error_of(assoc_to_list(t, _), E)), E-N,
    [existence_error(procedure, assoc_to_list/2)-yes]).
law(on(assoc_to_keys/2, nothing, N, error_of(assoc_to_keys(t, []), E)), E-N, [none-yes]).
% It is asked for the predicate where it should be defined.
law(( giver:export(giver:u1/1), taker:import(giver:u1/1), on(giver:u1/1, say(error), N, error_of(taker:u1(_), E)) ), E-N,
    [existence_error(procedure, giver:u1/1)-yes]).
% The hook has one answer, and can need the hook itself.
one_by_one(_, retry) :- member(X, [1, 2]), assertz(r1(X)).
law(on(r1/1, one_by_one, N, findall(X, r1(X), L)), L-N, [[1]-yes]).
below(_, retry) :- assertz(answer(r3/1, defined([r3(3)]))), r3(X), assertz(r2(X)).
law(on(r2/1, below, N, r2(X)), X-N, [3-yes]).
law(on(r4/1, defined([r4(1), r4(2)]), N, maplist(r4, [1, 2, X])), X-N, [1-yes, 2-yes]).
% Nobody is asked where calls of unknown predicates fail.
law((set_prolog_flag(silent:unknown, fail), on(silent:r5/0, stop, N, error_of(silent:r5, E))), E-N, [failed-no]).
% A declared predicate exists.
:- dynamic declared/1.
law(on(declared/1, stop, N, \+ declared(_)), N, [no]).

:- initialization(( check_laws('names that do not exist'), halt )).
