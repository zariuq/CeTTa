:- use_module(laws).
:- use_module(library(prolog_stack)).
:- use_module(library(lists)).
:- discontiguous law/3.

% Leave a caller after each call, so that a request really does have
% a return site. Tail calls need not retain such a frame.
touch(_).
outer(X, Inspect) :- middle(wrap(X), Inspect), touch(X).
middle(Y, Inspect) :- inner(Y, Inspect), touch(Y).
inner(Z, Inspect) :- prolog_current_frame(F), call(Inspect,F), touch(Z).

look(F) :-
    integer(F), prolog_frame_attribute(F,predicate_indicator,inner/2),
    prolog_frame_attribute(F,argument(1),wrap(red)),
    prolog_frame_attribute(F,context_module,user),
    prolog_frame_attribute(F,clause,R),
    clause_property(R,predicate(user:inner/2)).
ancestors(F) :-
    prolog_frame_attribute(F,parent,P), prolog_frame_attribute(P,parent,Q),
    prolog_frame_attribute(P,predicate_indicator,middle/2),
    prolog_frame_attribute(Q,predicate_indicator,outer/2),
    prolog_frame_attribute(F,level,LF), prolog_frame_attribute(P,level,LP),
    LF > LP, prolog_frame_attribute(F,pc,PC), integer(PC).
nearest(F) :-
    prolog_frame_attribute(F,parent_goal(Above),middle(wrap(red),_)),
    prolog_frame_attribute(Above,predicate_indicator,outer/2).
frames(F) :-
    get_prolog_backtrace(3, [A,B,C], [frame(F),goal_term_depth(0)]),
    prolog_stack_frame_property(A,predicate(user:inner/2)),
    prolog_stack_frame_property(B,predicate(user:middle/2)),
    prolog_stack_frame_property(C,predicate(user:outer/2)),
    prolog_stack_frame_property(A,level(X)), prolog_stack_frame_property(C,level(Y)),
    X > Y.
forward(X,Y) :-
    prolog_current_frame(F),
    garbage_collect,
    prolog_frame_attribute(F,goal,forward(A,B)), A==X, B==Y,
    prolog_frame_attribute(F,argument(1),Y), touch(X-Y).
either(X,More) :-
    ( X=left ; X=right ), prolog_current_frame(F),
    prolog_frame_attribute(F,has_alternatives,More).
again(0,Frame) :- !,
    garbage_collect, prolog_frame_attribute(Frame,predicate_indicator,retained/2).
again(N,Frame) :- M is N-1, again(M,Frame), touch(N).
retained(N,X) :-
    prolog_current_frame(F), again(N,F), prolog_frame_attribute(F,argument(2),X), touch(X).
shifted :- shift(ready), garbage_collect, garbage_collect_atoms,
    get_prolog_backtrace(3,Trace), Trace = [_|_], touch(done).

law(outer(red,look), ok, [ok]).
law(outer(red,ancestors), ok, [ok]).
law(outer(red,nearest), ok, [ok]).
law(outer(red,frames), ok, [ok]).
law((forward(X,Y),X==Y), yes, [yes]).
law(forward(blue,Y), Y, [blue]).
law(either(X,More), X-More, [left-true,right-false]).
law(retained(30,kept), yes, [yes]).
law((reset(shifted,ready,Rest), call(Rest)), ok, [ok]).
law(get_prolog_backtrace(0,T), T, [[]]).
law(prolog_frame_attribute(none,predicate_indicator,_), no, []).
law(prolog_frame_attribute(_,predicate_indicator,_), no, raises(instantiation_error)).
law(prolog_frame_attribute(bad,level,_), no, raises(type_error(frame_reference,bad))).
law((prolog_current_frame(F), prolog_frame_attribute(F,unknown,_)), no,
    raises(domain_error(frame_attribute,unknown))).
law((prolog_current_frame(F), prolog_frame_attribute(F,argument(0),_)), no,
    raises(domain_error(natural,0))).
law((prolog_current_frame(F), prolog_frame_attribute(F,argument(-1),_)), no,
    raises(domain_error(not_less_than_zero,-1))).
law((prolog_current_frame(F), prolog_frame_attribute(F,argument(bad),_)), no,
    raises(type_error(integer,bad))).
law((prolog_current_frame(F), prolog_frame_attribute(F,argument(50000),_)), no, []).

% A call before a final true/0 is not the last one, so the clause's frame stays.
keeps(X) :- below(Y), true, X = Y.
below(Y) :- asked(Y), true.
asked(Y) :- prolog_current_frame(F), ( prolog_frame_attribute(F, parent_goal, below(_)) -> Y = there ; Y = gone ).
above(X) :- asked_above(X), true.
asked_above(X) :- prolog_current_frame(F), ( prolog_frame_attribute(F, parent_goal, above(Y)), var(Y) -> X = there ; X = gone ).
law(keeps(X), X, [there]).
law(above(X), X, [there]).
% A module that does not have the predicate stands for the one that asks.
seen_from(M, X) :- in_frame(M, X), true.
in_frame(M, X) :- prolog_current_frame(F), ( prolog_frame_attribute(F, parent_goal, M:seen_from(_, _)) -> X = there ; X = gone ).
law(( member(M, [user, no_such_module, lists]), seen_from(M, X) ), M-X, [user-there, no_such_module-there, lists-there]).
law(( prolog_current_frame(F), prolog_frame_attribute(F, parent_goal, never_called(_)) ), x, []).

:- initialization(( check_laws(live_frames), halt )).
