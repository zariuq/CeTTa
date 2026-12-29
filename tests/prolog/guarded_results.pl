% Every eligible row has a fresh result at the last argument. A
% recursive call has to establish uniqueness all over again.
:- use_module(laws).
:- discontiguous law/3.

side(N,V) :- N < 0, V = -1.
side(N,V) :- N =:= 0, V = 0.
side(N,V) :- N > 0, V = 1.
opposite(N,V) :- N =\= 4, V is N-1.
opposite(N,V) :- N =:= 4, V is N+1.
ordered(A,B,V) :- A =< B, V = A.
ordered(A,B,V) :- A > B, V = B.
both(N,V) :- N >= 0, V = 7.
both(N,V) :- N =< 0, V = 7.
none(N,V) :- N > 0, V = N.
none(N,V) :- N < 0, V = N.
branch(N,V) :- N > 0, P is N-1, branch(P,A), branch(P,B), V is A+B.
branch(N,V) :- N =:= 0, V = 1.
branch(N,V) :- N =:= 0, V = 2.
ends(N,V) :- N =< 0, V = N.
ends(N,V) :- N > 0, P is N-1, ends(P,V).
incomplete(N,V) :- N > 0, V is N+1.
incomplete(_,other).
early(N,V) :- V =:= 5, V is N+1.
seen(N,V,D) :- side(N,V), deterministic(D), nonvar(D).

law(side(-9223372036854775808,X), X, [-1]).
law(side(0,X), X, [0]).
law(side(9223372036854775807,X), X, [1]).
law(side(1r3,X), X, [1]).
law(side(1.0,X), X, [1]).
law(side(1+2,X), X, [1]).
law(side(-1,1), ok, []).
law(side(_, _), ok, raises(instantiation_error)).
law(opposite(4,V), V, [5]).
law(opposite(5,V), V, [4]).
law(ordered(9223372036854775807,-9223372036854775808,V), V, [-9223372036854775808]).
law(ordered(4,4,V), V, [4]).
law(both(0,V), V, [7,7]).
law(none(0,V), V, []).
law(branch(1,V), V, [2,3,3,4]).
law(ends(260,V), V, [0]).
law(incomplete(1,V), V, [2,other]).
law(early(4,_), ok, raises(instantiation_error)).
law(seen(-1,V,D), V-D, [-1-false]).
law((freeze(X,X = -1), side(0,X)), X, []).
law((freeze(X,X = -1), side(-1,X)), X, [-1]).
law((side(-1,V),garbage_collect,V == -1),ok,[ok]).
law(call_with_depth_limit(ends(6,V),20,D), V-D, [0-8]).
law(call_with_inference_limit(side(-1,V),20,D), V-D, [-1-true]).

:- initialization((check_laws(guarded_results),halt)).
