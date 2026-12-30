% A choice preceding the first goal of a clause is outside its body.
% Calls within the body can own a fresh cut boundary at the same time.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

own(a,D) :- deterministic(D),nonvar(D).
own(b,D) :- deterministic(D),nonvar(D).
explicit(D) :- deterministic(D),true.
tail(D) :- deterministic(D).
separate(X,A,B) :- member(X,[a,b]),deterministic(A),explicit(B),nonvar(B).
forward(X,D) :- member(X,[a,b]),call(deterministic(D)),nonvar(D).
indirect(X,D) :- G=deterministic(D),member(X,[a,b]),G,nonvar(D).
observe(X,D) :- member(X,[a,b]),garbage_collect,deterministic(D),nonvar(D).
exposed(D) :- (deterministic(D);fail).
guarded(D) :- (deterministic(D)->true;false).
simple(D) :- (deterministic(D)->true).
soft(X,D) :- (member(X,[a,b]),deterministic(D)*->true;false).
delimited(X,D) :- member(X,[a,b]),once(deterministic(D)),nonvar(D).
protected(D) :- catch(deterministic(D),_,fail).
exits(X,D) :- setup_call_cleanup(true,member(X,[a,b]),true), deterministic(D),nonvar(D).
reused(a,D) :- !,(true;true),deterministic(D),nonvar(D).
reused(b,D) :- deterministic(D),nonvar(D).
left(X,D) :- member(X,[a,b]),tail(D),nonvar(D).
preserved(a,D) :- tail(D).
preserved(b,D) :- tail(D).
inside(outer,D) :- inside(inner,_), deterministic(D), nonvar(D).
inside(inner,one).
inside(inner,two).
select_value(N,V) :- N =:= 0, V is 55.
select_value(N,V) :- N =\= 0, V is 42.
observed(N,V,D) :- select_value(N,V), deterministic(D), nonvar(D).
later(N,V,D) :- select_value(N,V), garbage_collect, deterministic(D), nonvar(D).
folded(N,X) :- N =< 0, X=N.
folded(N,X) :- N > 0, M is N-1, folded(M,Y), X is Y+1.
observed_recursive(N,V,D) :- folded(N,V), deterministic(D), nonvar(D).
repeated(N,V) :- N >= 0, V is N.
repeated(N,V) :- N =< 0, V is N.
observed_twice(N,V,D) :- repeated(N,V), deterministic(D), nonvar(D).
without_last_calls(Goal) :-
    current_prolog_flag(last_call_optimisation,Old),
    setup_call_cleanup(set_prolog_flag(last_call_optimisation,false),Goal,
                       set_prolog_flag(last_call_optimisation,Old)).

law(own(X,D),X-D,[a-true,b-true]).
law(observed(0,V,D),V-D,[55-false]).
law(observed(1,V,D),V-D,[42-true]).
law(later(0,V,D),V-D,[55-false]).
law(observed_recursive(5,V,D),V-D,[5-false]).
law(observed_twice(0,X,D),X-D,[0-false,0-true]).
law(own(_,false),x,[]).
law(explicit(D),D,[true]).
law(separate(X,A,B),X-A-B,[a-false-true,b-true-true]).
law(forward(X,D),X-D,[a-false,b-true]).
law(indirect(X,D),X-D,[a-false,b-true]).
law(observe(X,D),X-D,[a-false,b-true]).
law(exposed(D),D,[false]).
law(guarded(D),D,[false]).
law(simple(D),D,[true]).
law(soft(X,D),X-D,[a-false,b-true]).
law(delimited(X,D),X-D,[a-true,b-true]).
law(protected(D),D,[true]).
law(exits(X,D),X-D,[a-false,b-true]).
law(reused(X,D),X-D,[a-false,a-true]).
law(inside(outer,D),D,[false,true]).
law(left(X,D),X-D,[a-false,b-true]).
law(preserved(X,D),X-D,[a-true,b-false]).
law(without_last_calls(left(X,D)),X-D,[a-true,b-true]).
law(without_last_calls(preserved(X,D)),X-D,[a-true,b-true]).
law(findall(D,deterministic(D),L),L,[[false]]).
law(findall(D,tail(D),L),L,[[false]]).
law(findall(D,explicit(D),L),L,[[true]]).

:- initialization((check_laws(choice_entry),halt),main).
