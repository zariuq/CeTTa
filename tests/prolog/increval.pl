% Revisions observed by a subgoal and by the callers that used its answers.
:- use_module(laws).
:- use_module(library(increval)).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic([datum/2], [incremental(true)]).
:- dynamic gate/1.
:- table (row/2, above/2, diamond/2, left_side/1, right_side/1) as incremental.
row(K,V) :- gate(yes), datum(K,V).
above(K,V) :- row(K,V).
diamond(K,V) :- row(K,V), above(K,V).
left_side(X) :- right_side(X).
right_side(X) :- left_side(X).
right_side(X) :- datum(a,X).

fresh :- retractall(gate(_)), retractall(datum(_,_)), abolish_all_tables, assertz(gate(yes)).
read_key(K) :- findall(V, above(K,V), _).
start :- fresh, assertz(datum(a,1)), assertz(datum(b,2)), read_key(a), read_key(b).
rows(L) :- findall(K-V, (member(K,[a,b]), above(K,V)), Xs), msort(Xs,L).
dependencies(G,L) :- findall(F, (incr_trans_depends(G,H), functor(H,F,_)), Fs), msort(Fs,L).
dirty(L) :-
    incr_invalid_subgoals(Goals),
    findall(F, (member(user:G, Goals), functor(G,F,_)), Fs), msort(Fs,L).

% gate is deliberately an ordinary predicate. Removing it makes a
% spurious invalidation of the other key observable.
law(( start, retractall(gate(_)), assertz(datum(a,3)), rows(L) ), L, [[b-2]]).
law(( start, retractall(gate(_)), retract(datum(b,2)), rows(L) ), L, [[a-1]]).
law(( start, retractall(gate(_)), assertz(datum(c,4)), rows(L) ), L, [[a-1,b-2]]).
law(( start, retractall(gate(_)), assertz(datum(_,3)), rows(L) ), L, [[]]).
law(( start, findall(K,is_incremental_subgoal(datum(K,_)),Ks), msort(Ks,L) ), L, [[a,b]]).
law(( start, incr_directly_depends(above(a,_),G) ), G, [row(a,_)]).
law(( start, dependencies(above(a,_),L) ), L, [[datum,row]]).
law(( start, findall(V,left_side(V),_), dependencies(left_side(_),L) ), L,
    [[datum,left_side,right_side]]).
law(( start, findall(V,diamond(a,V),_), dependencies(diamond(a,_),L) ), L,
    [[above,datum,datum,row,row]]).
law(( start, incr_assert(datum(a,3)), incr_is_invalid(row(K,_)) ), K, [a]).
law(( start, incr_asserta(datum(a,3)), dirty(Before), incr_table_update,
      dirty(After), rows(L) ), Before-After-L, [[above,row]-[]-[a-1,a-3,b-2]]).
law(( start, incr_retract(datum(b,2)), dirty(Before), incr_table_update,
      dirty(After), rows(L) ), Before-After-L, [[above,row]-[]-[a-1]]).
law(( start, incr_retractall(datum(a,_)), rows(L) ), L, [[b-2]]).
law(( start, incr_invalidate_call(above(a,_)), incr_invalid_subgoals(L) ), L,
    [[user:above(a,_)]]).
law(( start, incr_invalidate_calls(datum(b,_)), dirty(L) ), L, [[above,row]]).
law(( start, incr_invalidate_calls(row(a,_)), dirty(L) ), L, [[above,row]]).
law(( start, incr_invalidate_calls(unknown(_)), dirty(L) ), L, [[]]).
law(( start, read_key(c), incr_assertz(datum(c,3)), dirty(Which), above(c,V) ),
    Which-V, [[above,row]-3]).

% A shape mismatch can occur at a proper subterm, or only after
% following repeated variables on both sides. A shared solution
% with the same constructors must invalidate the old empty result.
touches(K,V,A,B,Changed) :-
    fresh, ignore(row(K,V)), assertz(datum(A,B)),
    ( incr_is_invalid(row(K,V)) -> Changed=yes ; Changed=no ).
law(touches(f(a,_),_,f(b,_),_,C), C, [no]).
law(touches(f(X),X,f(a),b,C), C, [no]).
law(touches(f(a),b,f(Y),Y,C), C, [no]).
law(touches(X,X,f(a),f(b),C), C, [no]).
law(touches(t(A,A),t(B,B),t(D,1),t(D,2),C), C, [no]).
law(touches(t(A,A),t(B,B),t(D,1),t(D,1),C), C, [yes]).
law(touches(X,X,t(1,2),t(Y,Y),C), C, [no]).
law(touches(X,X,t(1,2),t(_,_),C), C, [yes]).
law(touches([a,b|_],_,[a,b,c],x,C), C, [yes]).

% A monotonic source may refer to data that changes outside the engine.
:- dynamic ext/1.
:- dynamic stream/1 as monotonic.
:- table from_stream/1 as monotonic.
stream(X) :- ext(X).
from_stream(X) :- stream(X).
values(L) :- findall(X,from_stream(X),L).
law(( fresh, retractall(ext(_)), values(A), assertz(ext(a)), values(B),
      incr_propagate_calls(stream(b)), values(C), incr_propagate_calls(stream(a)),
      values(D) ), [A,B,C,D], [[[],[],[],[a]]]).

:- initialization(( check_laws(increval), halt )).
