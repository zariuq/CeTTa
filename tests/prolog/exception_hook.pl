:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

/* prolog:prolog_exception_hook/5 sees an exception before anybody gets it. */
:- multifile prolog:prolog_exception_hook/5.
:- dynamic prolog:prolog_exception_hook/5, saw/1, how/2.
prolog:prolog_exception_hook(Ball, Passed, Frame, Catcher, Debug) :-
    user:how(Ball, How), user:note(Ball, Frame, Catcher, Debug), call(user:How, Passed).
note(Ball, Frame, Catcher, Debug) :-
    prolog_frame_attribute(Frame, goal, Goal), strip_module(Goal, _, Plain), functor(Plain, Name, Arity),
    ( integer(Catcher) -> Caught = caught ; Caught = Catcher ),
    assertz(saw(seen(Ball, Name/Arity, Caught, Debug))).
passes(_).
fails(_) :- fail.
throws(_) :- throw(another).
changes(New, New).
collects(_) :- garbage_collect.

seen(Ball, How, Goal, Result, Seen) :-
    retractall(saw(_)), retractall(how(_, _)), assertz(how(Ball, How)),
    ( catch(Goal, E, true) -> ( nonvar(E) -> Result = got(E) ; Result = yes ) ; Result = no ),
    retractall(how(_, _)), findall(S, retract(saw(S)), Seen).
raise(X) :- deeper(X), nonvar(X).
deeper(X) :- throw(X).

law(seen(b, passes, raise(b), R, S), R-S, [got(b)-[seen(b, throw/1, caught, false)]]).
law(seen(b, fails, raise(b), R, _), R, [got(b)]).
law(seen(b, throws, raise(b), R, _), R, [got(another)]).
law(seen(b, changes(c(X,X)), raise(b), R, _), R, [got(c(Y,Y))]).
law(seen(f(_), collects, raise(f(_)), R, S), R-S, [got(f(_))-[seen(f(_), throw/1, caught, false)]]).
law(seen(b, passes, ( catch(raise(b), b, true), fail ), R, S), R-S, [no-[seen(b, throw/1, caught, false)]]).
law(seen(b, passes, catch(raise(b), E, throw(second(E))), R, S), R-S,
    [got(second(b))-[seen(b, throw/1, caught, false)]]).
law(seen(b, changes(c), catch(raise(b), c, true), R, _), R, [yes]).
law(seen(b, changes(c), catch(raise(b), b, true), R, _), R, [got(c)]).
law(( seen(error(_,_), passes, atom_length(_, _), got(error(E, _)), [seen(_, PI, C, D)]) ), [E,PI,C,D],
    [[instantiation_error, atom_length/2, caught, false]]).
law(( seen(error(_,_), passes, X is foo+1, got(error(E, _)), [seen(_, PI, _, _)]), var(X) ), E-PI,
    [type_error(evaluable, foo/0)-(is)/2]).
law(( seen(error(_,_), passes, no_such_predicate(1), got(error(E, _)), [seen(_, PI, _, _)]) ), E-PI,
    [existence_error(procedure, no_such_predicate/1)-(no_such_predicate/1)]).
law(( seen(b, passes, setup_call_cleanup(true, raise(b), assertz(saw(cleaned))), R, S) ), R-S,
    [got(b)-[seen(b, throw/1, caught, false), cleaned]]).
law(( seen(b, passes, findall(X, ( member(X, [1,2]), catch(raise(b), b, true) ), Xs), yes, S), length(S, N) ), Xs-N, [[1,2]-2]).
law(seen(b, passes, forall(raise(b), true), R, S), R-S, [got(b)-[seen(b, throw/1, caught, false)]]).
% What ends the program is not for the hook.
law(( seen(unwind(_), passes, thread_exit_here, _, S) ), S, [[]]).
thread_exit_here :- thread_create(thread_exit(x), T, []), thread_join(T, _).
% Exceptions that the hook deals with by itself are not shown to it.
nested(_) :- catch(throw(inner), inner, true), findall(x, catch(atom_length(_, _), _, true), [x]).
law(( seen(_, nested, raise(b), R, S), length(S, N) ), R-N, [got(b)-1]).
% The hook sees who called.
:- dynamic callers/1.
who(_) :- prolog_current_frame(F), callers_of(F, Ps), assertz(callers(Ps)).
callers_of(F, [Name|Ps]) :-
    prolog_frame_attribute(F, parent, P), !, prolog_frame_attribute(P, predicate_indicator, PI),
    ( PI = _:Name/_ -> true ; PI = Name/_ ), callers_of(P, Ps).
callers_of(_, []).
law(( retractall(callers(_)), seen(b, who, raise(b), _, _), callers(Ps), append(_, [throw|Rest], Ps),
     memberchk(raise, Rest) ), ok, [ok]).
law(( seen(b, passes, ( set_prolog_flag(debug, true), raise(b) ), _, [seen(_, _, _, D)]), set_prolog_flag(debug, false) ), D, [true]).
% A deep chain of handlers and many exceptions cost no more than their number.
many(0) :- !.
many(N) :- catch(throw(b), b, true), M is N-1, many(M).
law(( assertz(how(b, fails)), many(300), retractall(how(_, _)), aggregate_all(count, retract(saw(_)), N) ), N, [300]).

/* An exception that leaves a cleanup, which runs because of another one, is not shown. */
hidden(Goal, Result, Balls) :-
    retractall(saw(_)), retractall(how(_, _)), assertz(how(_, passes)),
    ( catch(Goal, E, true) -> ( nonvar(E) -> Result = got(E) ; Result = yes ) ; Result = no ),
    retractall(how(_, _)), findall(B, retract(saw(seen(B, _, _, _))), Balls).
law(hidden(setup_call_cleanup(true, throw(a), throw(b)), R, L), R-L, [got(a)-[a]]).
law(hidden(setup_call_cleanup(true, throw(a), throw(error(b, _))), R, L), R-L, [got(error(b, _))-[a]]).
law(hidden(setup_call_cleanup(true, throw(a), catch(throw(b), _, true)), R, L), R-L, [got(a)-[a, b]]).
law(hidden(setup_call_cleanup(true, true, throw(b)), R, L), R-L, [got(b)-[b]]).
law(hidden(setup_call_cleanup(true, fail, throw(b)), R, L), R-L, [got(b)-[b]]).
law(hidden(setup_call_cleanup(true, setup_call_cleanup(true, throw(a), throw(b)), throw(c)), R, L), R-L, [got(a)-[a]]).
/* There may be no room for a hook after a resource error. */
law(hidden(throw(error(resource_error(memory), _)), R, L), R-L, [got(error(resource_error(memory), _))-[]]).
law(hidden(throw(resource_error(memory)), R, L), R-L, [got(resource_error(memory))-[resource_error(memory)]]).

:- initialization(( check_laws(exception_hook), halt )).
