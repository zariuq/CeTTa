% Rules with =>: which one takes a call, and how a program reads, adds and
% removes them.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic((made/1, made/2, turn/1, home:made/1, never/1)).

% The answers of a goal that makes something, which goes away again.
with(Clauses, Goal) :-
    setup_call_cleanup(maplist(assertz, Clauses), Goal,
                       ( retractall(made(_)), retractall(made(_, _)), retractall(home:made(_)) )).
caught(Goal, Ball) :- catch((Goal, Ball = none), Ball, true).
all(Term, Goal, List) :- findall(Term, Goal, List).

% The call has to be an instance of the head.
size([], N) => N = 0.
size([_|T], N) => size(T, M), N is M+1.
law(size([a,b,c], N), N, [3]).
law(size([], 1), x, []).
law(size(_, _), x, raises(existence_error(matching_rule, size(_, _)))).
law(size([a|_], _), x, raises(existence_error(matching_rule, size(_, _)))).
law(caught(size(a, 1), E), E, [error(existence_error(matching_rule, size(a, 1)), context(size/2, _))]).

kind(1, T) => T = integer.
kind(1.0, T) => T = float.
kind(100000000000000000000, T) => T = big.
kind("a", T) => T = string.
kind(a, T) => T = atom.
kind([], T) => T = nil.
kind(f(), T) => T = nullary.
kind(f(a), T) => T = one.
kind(f(X, X), T) => T = same(X).
kind(f(_, _), T) => T = two.
kind(g(f(X, [Y|_])), T) => T = deep(X, Y).
law((member(X, [1, 1.0, 100000000000000000000, "a", a, [], f(), f(a), f(b,b), f(b,c), f(U,U), f(U,_), g(f(1,[2,3]))]), kind(X, T)), T,
    [integer, float, big, string, atom, nil, nullary, one, same(b), two, same(_), two, deep(1,2)]).
law((X is 10**20, kind(X, T)), T, [big]).
law(kind('[]', _), x, raises(existence_error(matching_rule, kind('[]', _)))).
law(kind(g(f(1,_)), _), x, raises(existence_error(matching_rule, kind(g(f(1,_)), _)))).

% Nothing happens to the call before a rule has taken it.
wait(a) => true.
wait(X) => X = b.
law((freeze(X, throw(woken)), caught(wait(X), Ball)), Ball, [woken]).
law((wait(X), X == b), X, [b]).
law((dif(X, b), wait(X)), X, []).
two(X, Y), X = Y => Y = done.
two(_, _) => true.
law(two(X, Y), X-Y, [done-done]).
law((freeze(X, throw(woken)), caught(two(X, 1), Ball)), Ball, [woken]).

% The first rule that takes the call is the only one.
first(1) => true.
first(_) => fail.
law(first(1), x, [x]).
law(first(2), x, []).
law(first(_), x, []).
many(X) => member(X, [1,2,3]).
many(_) => true.
law(many(X), X, [1,2,3]).
cut(X) => member(X, [1,2,3]), !.
law(cut(X), X, [1]).
later(X, Y) => ( X = 1, Y = a ; X = 2, Y = b ).
law(later(X, Y), X-Y, [1-a, 2-b]).
law(later(2, Y), Y, [b]).
none => true.
no, fail => true.
law(none, x, [x]).
law(caught(no, E), E, [error(existence_error(matching_rule, no), context(no/0, _))]).

% Guards.
pick(X, Y), member(Y, [1,2,3]), Y > X => true.
pick(_, Y) => Y = 0.
law((member(X, [0,1,3]), pick(X, Y)), X-Y, [0-1, 1-2, 3-0]).
less(X, Y), X < Y => true.
less(X, Y), \+ X < Y => fail.
law(less(1, 2), x, [x]).
law(less(2, 1), x, []).
law(caught(less(_, 1), E), E, [error(instantiation_error, context(system:(<)/2, _))]).
once_only(X), member(X, [1,2,3]) => true.
law(once_only(X), X, [1]).
law(once_only(3), x, [x]).
law(once_only(4), x, raises(existence_error(matching_rule, once_only(4)))).
given(X, G), G => X = yes.
given(X, _) => X = no.
law((member(G, [true, fail, member(_, [1,2]), (fail ; true)]), given(X, G)), X, [yes, no, yes, yes]).
law(given(_, _), x, raises(instantiation_error)).
law(given(_, 1), x, raises(type_error(callable, 1))).
law(caught(given(_, throw(b)), Ball), Ball, [b]).
inner(X, Y), member(Y, [1,2,3]), !, Y > X => true.
inner(_, Y) => Y = 0.
law(inner(0, Y), Y, [1]).
law(inner(1, _), x, []).
either(X), ( X == a ; X == b ) => true.
either(X), ( var(X) -> true ; X = c ) => true.
law((member(X, [a, b, c, V]), either(X)), X, [a, b, c, V]).
law(either(d), x, raises(existence_error(matching_rule, either(d)))).
sets(X), nb_setval(rule_choice, X), fail => true.
sets(X) => nb_getval(rule_choice, X).
law(sets(5), x, [x]).

% A rule that has taken a call leaves no choice behind, nor does its guard.
leaves(Goal, Choice) :-
    call_cleanup(Goal, Done = true), ( Done == true -> Choice = no ; Choice = yes ).
law(leaves(size([a,b], _), C), C, [no]).
law((member(X, [1, 3]), leaves(pick(X, _), C)), C, [no, no]).
law(leaves(once_only(_), C), C, [no]).
law(leaves(less(1, 2), C), C, [no]).
law(leaves(many(_), C), C, [yes, yes, no]).

% What the guard unifies an argument with is a part of the head.
head(X), X = f(Y) => made_of(Y).
head(X), g(Y) = X => made_of(Y).
head(X) => var(X).
made_of(_).
law((member(X, [f(1), g(2)]), head(X)), X, [f(1), g(2)]).
law(head(X), X, [_]).
law(head(h), x, []).
both(X, Y), X = f(Z), Y = Z => true.
both(_, _) => fail.
law(both(f(1), Y), Y, [1]).
law(both(f(1), 2), x, []).
law(both(_, _), x, []).
whole(X, Y), X = f(_), X = f(1) => Y = X.
whole(_, Y) => Y = other.
law((member(X, [f(_), f(1), f(2), _]), whole(X, Y)), Y, [f(1), f(1), other, other]).
after(X, Y), true, X = 1 => Y = one.
after(_, Y) => Y = other.
law((member(X, [1, 2, _]), after(X, Y)), Y, [one, other, other]).
test(X), var(X), X = 1 => true.
test(_) => fail.
law(test(X), X, [1]).
law(test(1), x, []).
twice(X, X), X = f(_) => true.
twice(_, _) => fail.
law((member(A-B, [f(1)-f(1), f(1)-f(2), a-a]), twice(A, B)), A-B, [f(1)-f(1)]).
named(X), user:(X = 1) => true.
named(_) => fail.
law(named(X), X, [1]).
round(X), X = f(X) => true.
round(_) => fail.
law((X = f(X), round(X)), y, [y]).
law(round(f(1)), y, []).

% Other modules, and calls that are built.
home:size([], N) => N = 0.
home:size([_|T], N) => size(T, M), N is M+10.
home:here(X) => there(X).
home:there(home).
there(user).
law(home:size([a,b], N), N, [11]).
law(home:here(X), X, [user]).
law(caught(home:size(a, _), E), E,
    [error(existence_error(matching_rule, home:size(a, _)), context(home:size/2, _))]).
law(caught(home:call(size, b, _), E), E, [error(existence_error(matching_rule, home:size(b, _)), context(home:size/2, _))]).
law((member(G, [size([a]), call(size, [a,b])]), call(G, N)), N, [1, 2]).
law(maplist(size, [[a],[b,c]], L), L, [[1,2]]).
law(call(kind, z, _), x, raises(existence_error(matching_rule, kind(z, _)))).
law(all(X, once_only(X), L), L, [[1]]).
law(forall(member(X, [a,b]), either(X)), x, [x]).

% The clauses of a predicate are all of one kind.
law(with([(made(1) => true)], caught(assertz((made(2) :- true)), E)), E,
    [error(permission_error(assert, procedure, made/1), context(system:assertz/1, _))]).
law(with([(made(1) => true)], caught(asserta(made(2)), E)), E,
    [error(permission_error(assert, procedure, made/1), context(system:asserta/1, _))]).
law(with([made(1)], caught(assertz((made(2) => true)), E)), E,
    [error(permission_error(assert, procedure, made/1), context(system:assertz/1, _))]).
law(with([home:made(1)], caught(assertz((home:made(2) => true)), E)), E,
    [error(permission_error(assert, procedure, home:made/1), context(system:assertz/1, _))]).
law(with([(made(1) => true)], ( retract((made(1) => true)), caught(made(1), E), assertz(made(2)), all(X, made(X), L) )), E-L,
    [error(existence_error(matching_rule, made(1)), context(made/1, _))-[2]]).
law(with([made(1)], ( retractall(made(_)), assertz((made(X) => X = 3)), made(Y) )), Y, [3]).
law(never(1), x, []).
law(assertz((made(_) => 1)), x, raises(type_error(callable, 1))).
law(assertz((_ => true)), x, raises(instantiation_error)).
law(assertz((1 => true)), x, raises(type_error(callable, 1))).
law(assertz((atom_length(_, _) => true)), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law(assertz('?=>'(made(X), (X > 1, !, 1))), x, raises(type_error(callable, (_ > 1, !, 1)))).

% Reading them, whole or with a part of the call.
law(clause(size(X, Y), B), size(X, Y)-B, [size([], N)-(N = 0), size([_|T], N1)-(size(T, M), N1 is M+1)]).
law(clause(head(X), B), X-B, [f(Y)-(!, made_of(Y)), g(Z)-(!, made_of(Z)), V-var(V)]).
law(clause(both(X, Y), B), X-Y-B, [f(Z)-Y-(Y = Z, !, true), _-_-fail]).
law(clause(whole(X, Y), B), X-Y-B, [X-Y-(X = f(_), X = f(1), !, Y = X), _-Y1-(Y1 = other)]).
law(clause(whole(f(1), Y), B), Y-B, [Y-(f(1) = f(_), f(1) = f(1), !, Y = f(1)), Y1-(Y1 = other)]).
law(clause(whole(g, Y), B), Y-B, [Y-(Y = other)]).
law((nth_clause(whole(_, _), 1, R), clause(whole(g, Y), B, R)), Y-B, [Y-(g = f(_), g = f(1), !, Y = g)]).
law(clause(pick(1, 2), B), B, [(member(2, [1,2,3]), 2 > 1, !, true), 2 = 0]).
law(clause(home:size([], _), B), B, [user:(_ = 0)]).
law(clause(home:here(_), B), B, [user:there(_)]).
law((nth_clause(first(_), 1, R), clause_property(R, P), P == fact), P, []).
law((member(P, [ssu, number_of_clauses(_), number_of_rules(_)]), predicate_property(first(_), P)), P,
    [ssu, number_of_clauses(2), number_of_rules(2)]).
law(predicate_property(there(_), ssu), x, []).
law(with([(made(1) => true)], ( retractall(made(_)), all(P, (member(P, [ssu, number_of_clauses(_)]), predicate_property(made(_), P)), L) )), L,
    [[ssu, number_of_clauses(0)]]).
law(with([(made(1) => true)], ( retractall(made(_)), assertz(made(1)), predicate_property(made(_), ssu) )), x, []).

% Removing them.
rules([(made(1) => a), (made(2) => b), '?=>'(made(X), (X = f(_), !, c)), '?=>'(made(Y), (Y > 1, !, d))]).
% What is left after a goal.
left(Goal, Bodies) :-
    rules(Rules), with(Rules, ( ( Goal -> true ; true ), all(B, clause(made(_), B), Bodies) )).
law(left(true, L), L, [[a, b, (!, c), (_ > 1, !, d)]]).
law(left(retract(made(_)), L), L, [[a, b, (!, c), (_ > 1, !, d)]]).
law(left(retract((made(_) :- _)), L), L, [[a, b, (!, c), (_ > 1, !, d)]]).
law(left(retract((made(2) => _)), L), L, [[a, (!, c), (_ > 1, !, d)]]).
law(left(retract((made(_) => b)), L), L, [[a, (!, c), (_ > 1, !, d)]]).
law(left(retract('?=>'(made(_), _)), L), L, [[a, b, (_ > 1, !, d)]]).
law(left(retract('?=>'(made(g(1)), _)), L), L, [[a, b, (!, c)]]).
law(left(forall(retract((made(_) => _)), true), L), L, [[(!, c), (_ > 1, !, d)]]).
law(left(retractall(made(g(_))), L), L, [[a, b, (!, c)]]).
law(left(retractall(made(1)), L), L, [[b, (!, c)]]).
law(left(retractall(made(_)), L), L, [[]]).
law(left(( clause(made(_), b, R), erase(R) ), L), L, [[a, (!, c), (_ > 1, !, d)]]).
law(left(abolish(made/1), L), L, [[]]).

% The rules of a grammar.
law(expand_term((w, [a] ==> [b]), [_, R]), R, [(w(A, B) => A = [b|C], B = [a|C])]).
small(N), N > 5 ==> [big].
small(_) ==> [little].
law((member(N, [3, 7]), phrase(small(N), L)), L, [[little], [big]]).

:- initialization(( check_laws(rule_choice), halt )).
