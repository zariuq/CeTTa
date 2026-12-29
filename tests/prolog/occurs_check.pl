% The flag occurs_check: a unification that would make a term contain itself
% succeeds if it is false, fails if it is true, and raises an error if it is
% error. each(Goal, Outcomes) gives what Goal does under these three.
:- use_module(laws).
:- dynamic open/2, kept/2.
:- discontiguous law/3.

each(Goal, Outcomes) :-
    findall(O, (member(Value, [false, true, error]), under(Value, outcome(Goal, O))), Outcomes).
under(Value, Goal) :-
    setup_call_cleanup(set_prolog_flag(occurs_check, Value), once(Goal),
                       set_prolog_flag(occurs_check, false)).
outcome(Goal, Outcome) :-
    (   catch(Goal, error(Error, _), true)
    ->  ( nonvar(Error) -> Outcome = Error ; Outcome = yes )
    ;   Outcome = no
    ).

law(current_prolog_flag(occurs_check, V), V, [false]).
law((under(error, current_prolog_flag(occurs_check, V))), V, [error]).
law(set_prolog_flag(occurs_check, perhaps), x, raises(domain_error(occurs_check, perhaps))).
law(set_prolog_flag(occurs_check, on), x, raises(domain_error(occurs_check, on))).
law(set_prolog_flag(occurs_check, 1), x, raises(type_error(atom, 1))).
law(set_prolog_flag(occurs_check, _), x, raises(instantiation_error)).

% The error has the variable and the term it was to have, as they were when the
% unification began.
law(each(X = f(X), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(f(X) = X, O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each((X = f(Y), Y = g(X)), O), O, [[yes, no, occurs_check(V, g(f(V)))]]).
law(each(p(X, Y) = p(f(Y), f(X)), O), O, [[yes, no, occurs_check(_, f(_))]]).
law(each((X = Y, X = f(Y)), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(f(X, Y) = f(Y, g(X)), O), O, [[yes, no, occurs_check(V, g(V))]]).
% What does not make a cycle is no concern of the flag. Terms that would not
% unify with cycles either just fail, wherever the difference is.
law(each((X = Y, Y = X, X = X), O), O, [[yes, yes, yes]]).
law(each(f(X, Y, X) = f(Y, g(_), g(_)), O), O, [[yes, yes, yes]]).
law(each(p(a, X) = p(b, f(X)), O), O, [[no, no, no]]).
law(each(p(X, a) = p(f(X), b), O), O, [[no, no, no]]).
law(each(p(X, X) = p(f(X), g(X)), O), O, [[no, no, no]]).
law(each(p(X, a) \= p(f(X), b), O), O, [[yes, yes, yes]]).
law(each(dif(p(X, a), p(f(X), b)), O), O, [[yes, yes, yes]]).

% Heads and bodies of clauses.
same(X, X).
pair(X, f(X)).
nested(X, g(h(X, Y), Y)).
crossed(X, X, Y, Y).
body(X) :- X = [a, b|X].
choice(X) :- ( X = f(X) -> true ; X = none ).
clauses(X, X).
clauses(a, b).
clauses(X, X).
clauses(c, d).
law(each(same(X, f(X)), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(pair(X, X), O), O, [[yes, no, occurs_check(V, f(V))]]).
law((each(nested(X, X), [F, T, occurs_check(V, g(h(W, _), _))]), V == W), F-T, [yes-no]).
law(each(crossed(X, f(Y), Y, g(X)), O), O, [[yes, no, occurs_check(V, g(f(V)))]]).
% The arguments of a head are unified one after the other.
law(each(crossed(X, f(X), a, b), O), O, [[no, no, occurs_check(V, f(V))]]).
law(each(crossed(a, b, X, f(X)), O), O, [[no, no, no]]).
law(each(body(_), O), O, [[yes, no, occurs_check(V, [a, b|V])]]).
law(each((choice(X), X == none), O), O, [[no, yes, occurs_check(V, f(V))]]).
law(each((findall(X, clauses(X, f(X)), L), length(L, 2)), O), O,
    [[yes, no, occurs_check(V, f(V))]]).

% A type test in the body can fail only after the head has finished.
% Neither a successful fallback nor the end of the search hides an error.
guarded(X, f(Y), Y) :- var(X).
guarded(X, _, ok) :- nonvar(X).
only_guard(X, f(Y), Y) :- var(X).
retry_guard(_, _, _).
retry_guard(X, f(Y), Y) :- var(X).
retry_guard(_, _, ok).
law(each(guarded(1,X,X), O), O, [[yes,yes,occurs_check(V,f(V))]]).
law(each(only_guard(1,X,X), O), O, [[no,no,occurs_check(V,f(V))]]).
law(each((retry_guard(1,X,X),fail), O), O, [[no,no,occurs_check(V,f(V))]]).
law(each(guarded(1,f(a),a), O), O, [[no,no,no]]).
law(each(guarded(_,f(a),a), O), O, [[yes,yes,yes]]).
law(from((retry_guard(1,X,X),fail), C), C, [retry_guard/3]).

% In the first two relations the wildcard row keeps the last column
% from excluding the head. In the third relation the column separates
% enough alternatives. The second argument is reached only on entry.
late_field(X, f(X), b).
late_field(_, _, _).
two_keys(_, _, _).
two_keys(X, f(X), b).
two_keys(X, f(X), c).
three_keys(_, _, _).
three_keys(X, f(X), b).
three_keys(X, f(X), c).
three_keys(X, f(X), d).
first_field(_, _, _).
first_field(X, b, f(X)).
law(each(late_field(X,X,a), O), O, [[yes,yes,occurs_check(V,f(V))]]).
law(each((two_keys(X,X,a),fail), O), O, [[no,no,occurs_check(V,f(V))]]).
law(each((three_keys(X,X,a),fail), O), O, [[no,no,no]]).
law(each((first_field(X,a,X),fail), O), O, [[no,no,no]]).
law((call_cleanup(two_keys(X,X,a),D=done),var(D)),ok,[ok]).
law((call_cleanup(three_keys(X,X,a),D=done),D==done),ok,[ok]).
law(under(false,outcome((two_keys(X,X,a), set_prolog_flag(occurs_check,error), fail),O)),
    O,[occurs_check(V,f(V))]).

% A new dynamic clause may change the next call's choice of columns.
% An invocation already suspended retains its original candidates.
% These two laws require the fresh dynamic lookup for the newer view.
% SWI can reuse the earlier choice after a call before the insertion.
% The distinction is described in docs/prolog.txt.
:- dynamic live_field/3.
populate :- retractall(live_field(_,_,_)), assertz(live_field(_,_,_)),
            assertz(live_field(X,f(X),b)).
law((populate, under(error,outcome((live_field(A,A,a),assertz(live_field(Y,f(Y),c)),fail),Old)),
     under(error,outcome((live_field(B,B,a),fail),New))),
    Old-New, [occurs_check(V,f(V))-no]).
law((populate, under(error,outcome((live_field(A,A,a),fail),Before)),
     snapshot((assertz(live_field(Y,f(Y),c)),under(error,outcome((live_field(B,B,a),fail),Inside)))),
     under(error,outcome((live_field(C,C,a),fail),After))),
    [Before,Inside,After], [[occurs_check(V,f(V)),no,occurs_check(W,f(W))]]).

% A test that asks whether terms unify.
law(each(\+ X = f(X), O), O, [[no, yes, occurs_check(V, f(V))]]).
law(each(X \= f(X), O), O, [[no, yes, occurs_check(V, f(V))]]).
law(each(forall(X = f(X), fail), O), O, [[no, yes, occurs_check(V, f(V))]]).
law(each(unifiable(X, f(X), _), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(unifiable(f(X, Y), f(g(Y), g(X)), _), O), O, [[yes, no, occurs_check(_, g(_))]]).
law(each(?=(X, f(X)), O), O, [[no, yes, occurs_check(V, f(V))]]).
law(each(unify_with_occurs_check(X, f(X)), O), O, [[no, no, no]]).
law(each(subsumes_term(f(X), f(f(X))), O), O, [[no, no, no]]).

% Built-ins that unify a result.
law(each(X =.. [f, b, X], O), O, [[yes, no, occurs_check(V, f(b, V))]]).
law(each((b_setval(cell, h(X)), b_getval(cell, X)), O), O, [[yes, no, occurs_check(V, h(V))]]).
law(each(sort([f(X)], [X]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(msort([f(X)], [X]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law((each(term_variables(f(X), X), [F, T, occurs_check(V, [W|_])]), V == W), F-T, [yes-no]).
law(each(bagof(X, member(X, [f(Y)]), [Y]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(setof(X, member(X, [f(Y)]), [Y]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(findall(a, true, L, L), O), O, [[yes, no, occurs_check(V, [a|V])]]).
law(each(append([X], [], [f(X)]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(nth0(0, [f(X)], X), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(maplist(=(X), [f(X)]), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each((term_to_atom(T, 'g(X,f(X))'), T = g(Y, Y)), O), O, [[yes, no, occurs_check(_, f(_))]]).
% These copy, compare or replace, and unify nothing with itself.
law(each(copy_term(X-Y, X-f(X-Y)), O), O, [[yes, yes, yes]]).
law(each((nb_setval(cell, f(X)), nb_getval(cell, X)), O), O, [[yes, yes, yes]]).
law(each((T = f(a), setarg(1, T, T), cyclic_term(T)), O), O, [[yes, yes, yes]]).
law(each((nb_getval(cycle, C), C == C, C = f(_), D = C, D = f(E), E = f(_)), O), O,
    [[yes, yes, yes]]).
law(each((nb_getval(cycle, C), _ = g(C, _)), O), O, [[yes, yes, yes]]).
law((under(true, (nb_getval(cycle, C), ( X = g(C, X) -> true ; X = none )))), X, [none]).

% The database.
law(each((retractall(open(_, _)), assertz(open(X, X)), open(Y, f(Y))), O), O,
    [[yes, no, occurs_check(V, f(V))]]).
law(each((retractall(open(_, _)), assertz(open(X, X)), retract(open(Y, f(Y)))), O), O,
    [[yes, no, occurs_check(V, f(V))]]).
law(each((retractall(open(_, _)), assertz(open(X, X)), retractall(open(Y, f(Y))),
          \+ clause(open(_, _), true)), O), O,
    [[yes, no, occurs_check(V, f(V))]]).
law(under(error, outcome(clause(same(X, f(X)), true), O)), O, [occurs_check(V, f(V))]).
% The error ends the goal that raised it, and nothing after that.
law((under(error, catch(retractall(open(X, f(X))), error(occurs_check(_, _), _), true)),
     ( fail ; true )), x, [x]).
from(Goal, From) :- under(error, catch(Goal, error(_, context(From, _)), true)).
law(from(X = f(X), C), C, [system:(=)/2]).
law(from(X \= f(X), C), C, [system:(\=)/2]).
law(from(same(X, f(X)), C), C, [same/2]).
law((assertz(open(_, _)), member(G, [open(X, f(X)), retract(open(X, f(X)))]),
     retractall(open(_, _)), assertz(open(Y, Y)), from(G, C)), C, [open/2, system:retract/1]).
taken(X) :- retract(open(X, f(X))).
later(X) :- atom_length(abc, 2), X = 1.
later(_).
later(X, Y) :- atom_length(abc, 3), X = 1, Y = 1.
later(X, X).
law(from(taken(_), C), C, [system:retract/1]).
law(from((later(X), later(X, f(X)), false), C), C, [later/2]).
law((member(G, [clause(same(X, f(X)), _), retractall(open(X, f(X)))]), from(G, C)), C,
    [system:clause/2, system:retractall/1]).

% Goals that wait. What is woken does not raise the error, but a goal that
% dif/2 or when/2 starts with does.
law((each((freeze(X, true), X = f(X)), [F, T, occurs_check(V, f(W))]), V == W), F-T, [yes-no]).
law(each((freeze(X, Y = f(Y)), X = 1), O), O, [[yes, no, occurs_check(V, f(V))]]).
law(each(dif(X, f(X)), O), O, [[yes, yes, occurs_check(V, f(V))]]).
law(each((dif(X, f(Y)), X = Y), O), O, [[yes, yes, yes]]).
law(each((dif(X, f(Y)), X = f(f(Y))), O), O, [[yes, yes, yes]]).
law(each((dif(f(X, Y), f(Y, Z)), Z = g(X), X = Y), O), O, [[yes, yes, yes]]).
law(each(when(?=(X, f(X)), true), O), O, [[yes, yes, occurs_check(V, f(V))]]).
law(under(true, (when(?=(X, f(Y)), W = woken), X = f(f(Y)))), W, [woken]).

% A handler whose ball would have to contain itself does not catch, and with
% error the ball is replaced by that error, which only an outer handler sees.
law(each(catch(throw(b(_)), b(_), true), O), O, [[yes, yes, yes]]).
ball(B) :- catch(( catch(throw(b(X, f(X))), b(Y, Y), true), B = none ), B, true).
law(under(false, ball(B)), B, [none]).
law(under(true, ball(B)), B, [b(V, f(V))]).
law((under(error, ball(B)), B = error(occurs_check(_, T), _)), T, [f(_)]).
cleaned(Log) :-
    nb_setval(log, no),
    catch(setup_call_catcher_cleanup(true, throw(b(X, f(X))), exception(b(Y, Y)),
                                     nb_setval(log, yes)),
          b(_, _), true),
    nb_getval(log, Log).
law((member(V, [false, true, error]), under(V, cleaned(L))), V-L, [false-yes, true-no, error-no]).

% A retry can reuse a discarded local number, but the variables
% reachable through the permanent update are still the old ones.
retired_slots(Pause, Out) :-
    Cell = f(before),
    ( functor(Held,held,96), nb_setarg(1,Cell,Held),
      functor(Temp,temp,96), arg(17,Temp,V),
      \+ unify_with_occurs_check(V,Temp), call(Pause), fail
    ; true ),
    arg(1,Cell,T), arg(17,T,X), freeze(X,Out=woken),
    functor(Fresh,temp,96), arg(17,Fresh,Y),
    X \== Y, unify_with_occurs_check(Y,T),
    \+ unify_with_occurs_check(X,Fresh),
    var(Out), X=ok, arg(17,Y,ok).
law((member(Pause,[true,garbage_collect]), retired_slots(Pause,Out)), Pause-Out,
    [true-woken,garbage_collect-woken]).

:- initialization(( X = f(X), nb_setval(cycle, X), check_laws(occurs_check), halt ), main).
