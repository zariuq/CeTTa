% Calls of grammar bodies between any two terms, and catch_with_backtrace/3.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

a --> [a].
as --> [].
as --> [a], as.
rest(Rest, Rest, []).
calls_m:a --> [b].

law(call_dcg(a, [a,b], R), R, [[b]]).
law(call_dcg(as, [a,a,b], R), R, [[a,a,b], [a,b], [b]]).
law(call_dcg((as,!), [a], R), R, [[a]]).
law((member(X, [1,2]), call_dcg((as,!), [a], _)), X, [1,2]).
law(call_dcg((a,!,as), [a,a], R), R, [[a], []]).
law(call_dcg("ab", `abc`, R), R, [`c`]).
law(call_dcg([a,b], L, x), L, [[a,b|x]]).
law(call_dcg([], foo, X), X, [foo]).
law(call_dcg({X = 1}, foo, Y), X-Y, [1-foo]).
law(call_dcg({fail}, foo, _), x, []).
law(call_dcg(\+ a, [b], X), X, [[b]]).
law(call_dcg((a -> [] ; [b]), [b], X), X, [[]]).
law(call_dcg(rest(X), [a], Y), X-Y, [[a]-[]]).
law(call_dcg(call([X,Y]>>(X = [_|Y])), [b,c], R), R, [[c]]).
law(call_dcg(calls_m:a, [b], R), R, [[]]).
law(calls_m:call_dcg(a, [b], R), R, [[]]).
law(call_dcg(a, foo, _), x, []).
law(call_dcg(a, [a|foo], R), R, [foo]).
law(call_dcg(_, [], _), x, raises(instantiation_error)).
law(call_dcg(calls_m:_, [], _), x, raises(instantiation_error)).
law(call_dcg((a,_), [a], _), x, raises(instantiation_error)).
law(call_dcg(1, [], _), x, raises(type_error(callable, 1))).
law(call_dcg([a|b], [a], _), x, raises(type_error(list, [a|b]))).
law(call_dcg(nosuch, [b], _), x, raises(existence_error(procedure, nosuch/2))).
law((numlist(1, 50000, L), call_dcg(L, In, []), In == L), x, [x]).

law(catch_with_backtrace(member(X, [1,2,3]), _, true), X, [1,2,3]).
law(catch_with_backtrace((member(X, [1,2,3]), X >= 2, !), _, true), X, [2]).
law(catch_with_backtrace(throw(oops), Ball, true), Ball, [oops]).
law(catch_with_backtrace(throw(oops), Ball, member(X, [1,2])), Ball-X, [oops-1, oops-2]).
law(catch_with_backtrace(throw(oops), other, true), x, throws(oops)).
law(catch_with_backtrace(atom_length(_, _), error(E, _), true), E, [instantiation_error]).
law((catch_with_backtrace((X = 1, throw(oops)), oops, true), var(X)), x, [x]).
law(catch_with_backtrace(fail, _, true), x, []).

:- initialization(( check_laws(calls), halt )).
