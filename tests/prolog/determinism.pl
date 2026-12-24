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

:- initialization(( check_laws(determinism), halt )).
