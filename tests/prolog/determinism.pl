% Goals and predicates that have to succeed exactly once, what a control
% construct is wherever a goal stands, and what a clause keeps of its body.
:- use_module(laws).
:- dynamic p/1, added/1.
:- discontiguous law/3.

n(1). n(2).
d(_).
f(_) :- fail.
p(1).
u:p(1).

% A program's own definition of a construct is only found by call/N.
before :- $(true).
$(_) :- write(own).
($) :- write(own).
'|'(_, _) :- write(own).
after :- $(true).

law(before, x, [x]).
law(after, x, [x]).
law((n(X), $), X, [1]).
law(call($(true)), x, [x]).
law((G = $(true), G), x, [x]).
law(user:($(true)), x, [x]).
law(with_output_to(string(S), call($, true)), S, ["own"]).
law((fail '|' n(X)), X, [1, 2]).
law(with_output_to(string(S), call('|', true, true)), S, ["own"]).

law($(n(_)), x, raises(determinism_error(n(1), det, nondet, goal))).
law($((n(X), X > 1)), X, [2]).
law($(f(1)), x, raises(determinism_error(f(1), det, fail, goal))).
law($(d(X)), X, [_]).
law($((n(X), !)), X, [1]).
law((n(X), $(d(X))), X, [1, 2]).
law($(_), x, raises(instantiation_error)).
law($(1), x, raises(type_error(callable, $(1)))).
law($((fail, 1)), x, raises(type_error(callable, $((fail, 1))))).

guard(X) :- n(X), $, d(X).
guard_nondet(X) :- $, n(X), true.
guard_fail(X) :- $, f(X), true.
guard_cut(X) :- $, n(X), !.
guard_last :- d(1), ($).
guard_twice(X) :- $, $, d(X), true.
guard_branch(X) :- n(X), ( X == 1 -> true ; $ ), n(_), true.
guard_condition(X) :- ( ( $, n(X) ) -> true ; true ), d(_), true.
guard_throw :- $, throw(ball), true.
law(guard(X), X, [1]).
law(guard_nondet(_), x, raises(determinism_error(guard_nondet/1, det, nondet, guard))).
law(guard_nondet(2), x, [x]).
law(guard_fail(_), x, raises(determinism_error(guard_fail/1, det, fail, guard))).
law(guard_cut(X), X, [1]).
law(guard_last, x, [x]).
law(guard_twice(X), X, [_]).
law(guard_branch(_), x, raises(determinism_error(guard_branch/1, det, nondet, guard))).
law(guard_condition(X), X, [1]).
law(guard_throw, x, throws(ball)).
law(clause(guard(X), B), B, [(n(X), $, d(X))]).

:- det(one/1).
one(X) :- n(X), true.
:- det(none/1).
none(X) :- f(X), true.
:- det(fine/1).
fine(X) :- n(X), !.
:- det(m2:elsewhere/1).
m2:elsewhere(X) :- user:n(X), true.
law(one(_), x, raises(determinism_error(one/1, det, nondet, property))).
law(one(2), x, [x]).
law(one(3), x, raises(determinism_error(one/1, det, fail, property))).
law(none(_), x, raises(determinism_error(none/1, det, fail, property))).
law(\+ none(_), x, raises(determinism_error(none/1, det, fail, property))).
law(fine(X), X, [1]).
law(m2:elsewhere(_), x, raises(determinism_error(m2:elsewhere/1, det, nondet, property))).
law(predicate_property(one(_), det), x, [x]).
law(predicate_property(n(_), det), x, []).
law(( set_prolog_flag(determinism_error, silent),
      findall(X, one(X), L), findall(X, guard_nondet(X), M), findall(X, $(n(X)), N),
      set_prolog_flag(determinism_error, error) ), [L, M, N], [[[1, 2], [1, 2], [1]]]).

% A long chain of calls that end in one another does not fill the memory.
:- det(count/1).
count(0) :- !.
count(N) :- N1 is N-1, count(N1).
guarded(0) :- !.
guarded(N) :- N > 0, $, N1 is N-1, guarded(N1).
law(count(300000), x, [x]).
law(guarded(300000), x, [x]).

% A clause calls a variable, and refuses one that nothing can bind.
law((assertz((added(X) :- X)), clause(added(X), B), retractall(added(_))), B, [call(_)]).
law((assertz((added(X) :- \+ X)), clause(added(X), B), retractall(added(_))), B, [\+ call(_)]).
law((assertz((added(X) :- u:X)), clause(added(X), B), retractall(added(_))), B, [call(u:_)]).
law((assertz((added(_) :- p(1) '|' p(2))), clause(added(_), B), retractall(added(_))), B, [(p(1) ; p(2))]).
law((assertz((added(_) :- u:(p(1), p(2)))), clause(added(_), B), retractall(added(_))), B,
     [(u:p(1), u:p(2))]).
law((assertz((added(_) :- u:(\+ p(1)))), clause(added(_), B), retractall(added(_))), B, [\+ u:p(1)]).
law((assertz((added(_) :- u:v:p(1))), clause(added(_), B), retractall(added(_))), B, [v:p(1)]).
law((assertz((added(_) :- u:!)), clause(added(_), B), retractall(added(_))), B, [!]).
law(assertz((added(_) :- _)), x, raises(instantiation_error)).
law(assertz((added(_) :- true, _)), x, raises(type_error(callable, (true, _)))).
law(assertz((added(_) :- true, 1)), x, raises(type_error(callable, (true, 1)))).
law(assertz((added(_) :- \+ 1)), x, raises(type_error(callable, \+ 1))).
law(assertz((added(_) :- $(1))), x, raises(type_error(callable, $(1)))).
law(assertz((added(_) :- _:p(1))), x, raises(instantiation_error)).
law(assertz((added(_) :- 3:p(1))), x, raises(type_error(module, 3))).
law(assertz((added(_) :- 3:u:p(1))), x, raises(type_error(module, 3))).
law(assertz((added(_) :- _:u:p(1))), x, raises(instantiation_error)).
law(clause(added(_), _), x, []).

law(call((fail, 1)), x, raises(type_error(callable, (fail, 1)))).
law(call((fail, _)), x, []).
law(call((fail, \+ 1)), x, raises(type_error(callable, (fail, \+ 1)))).
law(call((fail, 3:p(1))), x, raises(type_error(module, 3))).
law(call((3:u:p(1), true)), x, raises(type_error(module, 3))).
law(call((u:3:p(1), true)), x, raises(type_error(module, 3))).
law(call((3:4:p(1), true)), x, raises(type_error(module, 3))).
law(call((f(X):u:p(1) -> true ; true)), X, raises(type_error(module, f(_)))).
law(call(\+ 3:u:p(1)), x, raises(type_error(module, 3))).
law(call(([]:p(1), true)), x, raises(type_error(module, []))).
law(call((_:p(1), true)), x, raises(instantiation_error)).
law(call((user:_:p(1), true)), x, raises(instantiation_error)).
law(call((_:u:p(1), true)), x, [x]).
law(call(user:u:(p(1), true)), x, [x]).
law(call(3:u:(p(1), true)), x, raises(type_error(atom, 3))).
law((X = (true, X), call(X)), x, raises(representation_error(cyclic_term))).

% A goal ends with an answer behind which no clause can match, whichever arguments tell
% the clauses apart. Each answer with whether the goal ended with it.
ends(Goal, Ends) :-
    findall(End, ( call_cleanup(Goal, Done = true), ( Done == true -> End = last ; End = more ) ), Ends).
bound(g, g, g). bound(g, v, v). bound(v, g, v). bound(v, v, v).
both_lists([], [], _). both_lists([_|_], [], _). both_lists([], [_|_], _).
event(event(added, _)). event(event(removed, _)). event(event(changed, _)). event(defer(_)).
deep(f(g(h(1)))). deep(f(g(h(2)))). deep(f(g(h(3)))).
text("abc", 1). text("abd", 2). text("abc", 3).
number(1.0, a). number(2.0, b). number(1, c).
number(100000000000000000000, d). number(100000000000000000001, e).
same(X, X, 1). same(a, b, 2). same(a, _, 3).
law((member(G, [bound(v, g, _), bound(g, _, _), bound(_, v, _), bound(g, g, _), bound(g, g, v)]),
     ends(G, L)), G-L,
    [bound(v, g, _)-[last], bound(g, _, _)-[more, last], bound(_, v, _)-[more, last],
     bound(g, g, _)-[last], bound(g, g, v)-[]]).
law((member(G, [both_lists([a], [], 1), both_lists([], [b], 1), both_lists([a], [b], 1)]),
     ends(G, L)), G-L,
    [both_lists([a], [], 1)-[last], both_lists([], [b], 1)-[last], both_lists([a], [b], 1)-[]]).
law((member(G, [event(event(added, 1)), event(event(removed, 1)), event(event(changed, 1)),
     event(defer(1)), event(event(_, 1)), event(event(other, 1))]), ends(G, L)), G-L,
    [event(event(added, 1))-[last], event(event(removed, 1))-[last], event(event(changed, 1))-[last],
     event(defer(1))-[last], event(event(_, 1))-[more, more, last], event(event(other, 1))-[]]).
law((member(G, [deep(f(g(h(1)))), deep(f(g(h(2)))), deep(f(g(h(3)))), deep(f(g(_)))]), ends(G, L)), G-L,
    [deep(f(g(h(1))))-[last], deep(f(g(h(2))))-[last], deep(f(g(h(3))))-[last],
     deep(f(g(_)))-[more, more, last]]).
law((member(G, [text("abc", _), text("abd", _), text(_, 1), text("zz", _)]), ends(G, L)), G-L,
    [text("abc", _)-[more, last], text("abd", _)-[last], text(_, 1)-[last], text("zz", _)-[]]).
law((member(G, [number(1.0, _), number(1, _), number(2.0, _), number(100000000000000000000, _),
     number(100000000000000000001, _)]), ends(G, L)), G-L,
    [number(1.0, _)-[last], number(1, _)-[last], number(2.0, _)-[last],
     number(100000000000000000000, _)-[last], number(100000000000000000001, _)-[last]]).
law((member(G, [same(a, b, _), same(a, a, _), same(b, b, _), same(b, c, _), same(_, _, _)]),
     ends(G, L)), G-L,
    [same(a, b, _)-[more, last], same(a, a, _)-[more, last], same(b, b, _)-[last], same(b, c, _)-[],
     same(_, _, _)-[more, more, last]]).
law((member(H, [bound(v, g, _), event(event(removed, _)), deep(f(g(h(1))))]),
     ends(clause(H, _), L)), H-L,
    [bound(v, g, _)-[last], event(event(removed, _))-[last], deep(f(g(h(1))))-[last]]).

% What has been retracted leaves no choice either.
:- dynamic kept/2, one_of/1.
filled :- retractall(kept(_, _)), forall(between(1, 5, I), assertz(kept(k, I))).
law((filled, retract(kept(k, 5)), !, member(G, [kept(k, 4), kept(k, 3), kept(k, _), kept(_, _)]),
     ends(G, L)), G-L,
    [kept(k, 4)-[last], kept(k, 3)-[last], kept(k, _)-[more, more, more, last],
     kept(_, _)-[more, more, more, last]]).
law((filled, once(retract(kept(k, 5))), once(retract(kept(k, 4))), ends(kept(k, 3), L),
     once(retract(kept(k, 1))), ends(retract(kept(k, 2)), M), ends(kept(_, _), N),
     ends(retract(kept(k, 3)), O), ends(kept(_, _), P)), [L, M, N, O, P],
    [[[last], [last], [last], [last], []]]).
law((assertz(one_of(1)), assertz(one_of(2)), once(retract(one_of(2))), ends(one_of(_), L),
     ends(clause(one_of(_), true), M), ends(retract(one_of(_)), N), ends(one_of(_), O)), [L, M, N, O],
    [[[last], [last], [last], []]]).
% A goal goes on with the clauses that were there when it began.
law((filled, findall(I, ( kept(k, I), ( I == 2 -> retract(kept(k, 3)), assertz(kept(k, 9)) ; true ) ),
     L), findall(I, kept(k, I), M)), L-M, [[1, 2, 3, 4, 5]-[1, 2, 4, 5, 9]]).

% So long loops need no more memory than short ones.
choices(0) :- !.
choices(N) :- bound(v, g, _), event(event(removed, 1)), N1 is N-1, choices(N1).
queued(N) :- retractall(one_of(_)), forall(between(1, N, I), assertz(one_of(I))), taken(0, N).
taken(N, All) :- retract(one_of(_)), !, N1 is N+1, taken(N1, All).
taken(N, N).
law(choices(1000000), x, [x]).
law(queued(20000), x, [x]).

:- initialization(( check_laws(determinism), halt )).
