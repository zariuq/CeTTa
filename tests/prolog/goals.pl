% Goals inside goals: what a call or a clause makes of variables, modules,
% conditions and cycles in its control constructs, at any depth.
:- use_module(laws).
:- dynamic law/3, s/1, inner:t/0.
:- discontiguous law/3.

m(1). m(2).
u:m(1). u:m(2).
v:m(9).
inner:here.

% What a clause with this body keeps of it, and its answers.
stored(M, B, Kept) :- assertz((s(M) :- B)), clause(s(M), Kept), retractall(s(_)).
ran(B) :- assertz((s(B) :- B)), findall(B, s(B), L), retractall(s(_)), member(B, L).

% A variable is called and has its own cuts, even if it is bound to a cut by
% the time that the goals around it run.
law((X = !, m(Y), X), Y, [1, 2]).
law((X = !, \+ (m(Y), X, Y == 2)), x, []).
law((X = !, m(Y), \+ \+ (true, X)), Y, [1, 2]).
law((X = !, m(Y), u:(true, X)), Y, [1, 2]).
law((X = !, m(Y), u:(true, u:(true, X))), Y, [1, 2]).
law((X = !, m(Y), u:(X -> true ; true)), Y, [1, 2]).
law((X = !, m(Y), $((true, X))), Y, [1, 2]).
law((X = (m(_), !), m(Y), u:(true, X)), Y, [1, 2]).
law((X = 3, m(_), u:(true, X)), x, raises(type_error(callable, 3))).
law((X = 3, m(_), \+ (true, X)), x, raises(type_error(callable, 3))).
law(ran((X = !, \+ (m(Y), X, Y == 2))), x, []).
law(ran((X = !, m(Y), u:(true, X))), Y, [1, 2]).
law((m(Y), u:(m(_), !)), Y, [1]).
law((m(Y), u:(true, u:!)), Y, [1]).
law((m(Y), \+ (true, !, fail)), Y, [1, 2]).
law(ran(\+ \+ \+ \+ \+ \+ \+ \+ \+ \+ (m(X), !, X == 2)), x, []).

% A qualifier goes to the goals behind it, and the innermost one counts. A
% variable there has to be bound when a goal runs that needs a module.
law((M = v, M:(true, m(X))), X, [9]).
law((M = v, u:M:(true, m(X))), X, [9]).
law((M = v, M:u:(true, m(X))), X, [1, 2]).
law((M = 3, M:u:(true, m(X))), X, [1, 2]).
law((M = 3, M:(true, m(_))), x, raises(type_error(atom, 3))).
law((M = 3, M:(true, !)), x, [x]).
law((M = 3, M:(true, \+ fail)), x, [x]).
law((M = u, m(Y), M:(m(_), !)), Y, [1]).
law((M = u, m(Y), M:!), Y, [1]).
law((M = u, m(Y), call(M:!)), Y, [1, 2]).
law((M = u, \+ (m(Y), M:!, Y == 2)), x, [x]).
law((M = v, X = (m(_), !), m(Y), M:X), Y, [1, 2]).
law((true, _:u:m(X)), X, [1, 2]).
law((true, _:m(_)), x, raises(instantiation_error)).
law((true, \+ _:m(_)), x, raises(instantiation_error)).
law((true, u:_), x, raises(instantiation_error)).
law((true, _:3), x, raises(type_error(callable, (true, _:3)))).
law(call(_:(true, !)), x, raises(instantiation_error)).
law(call(_:u:m(_)), x, raises(instantiation_error)).
law(call(_:u:(true, m(_))), x, raises(instantiation_error)).
law(call(u:_:(true, m(_))), x, raises(instantiation_error)).
law(findall(_, _:u:m(_), _), x, raises(instantiation_error)).
law(u:findall(_, (m(_), 3), _), x, raises(type_error(callable, (m(_), 3)))).
law(u:once((m(_), 3)), x, raises(type_error(callable, (m(_), 3)))).
law(u:call((m(_), 3)), x, raises(type_error(callable, (m(_), 3)))).

law(stored(M, M:(m(1), !), K), K, [(call(_:m(1)), !)]).
law(stored(M, M:(m(1), m(2)), K), K, [(call(A:m(1)), call(A:m(2)))]).
law(stored(M, M:(\+ m(1)), K), K, [\+ call(_:m(1))]).
law(stored(M, M:(m(1) -> ! ; m(2)), K), K, [(call(A:m(1)) -> ! ; call(A:m(2)))]).
law(stored(M, M:(true, u:m(1)), K), K, [(true, u:m(1))]).
law(stored(M, M:write(a), K), K, [call(_:write(a))]).
law(stored(M, M:!, K), K, [!]).
law(stored(M, M:u:m(1), K), K, [u:m(1)]).
law(stored(M, u:M:m(1), K), K, [call(_:m(1))]).
law(stored(_, _:!, _), x, raises(instantiation_error)).
law(stored(_, _:(m(1), m(2)), _), x, raises(instantiation_error)).
law(stored(M, M:3:m(1), _), x, raises(type_error(module, 3))).
law(stored(M, M:_, _), x, raises(instantiation_error)).
law(stored(M, M:3, _), x, raises(instantiation_error)).
law(stored(M, M:(true, 3), _), x, raises(instantiation_error)).
law(stored(M, (true, M:3), _), x, raises(type_error(callable, (true, _:3)))).
law(stored(M, \+ M:3, _), x, raises(type_error(callable, \+ _:3))).
law(stored(_, u:3, _), x, raises(type_error(callable, 3))).
law(stored(_, u:(true, 3), _), x, raises(type_error(callable, (true, 3)))).
law(stored(_, u:_, _), x, raises(instantiation_error)).
law(ran((M = u, m(Y), M:(m(_), !))), Y, [1]).
law(ran((M = 3, M:u:m(X))), X, [1, 2]).

% A condition is one where it is written as such, also with a module before
% the whole. Behind a module of its own it leaves the other branch alone.
law(u:(m(X) -> true ; true), X, [1]).
law(u:(m(X) *-> true ; true), X, [1, 2]).
law(u:(fail -> true ; m(X)), X, [1, 2]).
law(u:((fail ; m(X)) -> true ; true), X, [1]).
law((M = u, M:(m(X) -> true ; true)), X, [1]).
law((X = true, u:(X -> fail ; true)), x, []).
law((u:(true -> fail) ; true), x, [x]).
law((u:(m(_) *-> fail) ; true), x, [x]).
law((u:(m(X) -> true) ; X = none), X, [1, none]).
law(u:(u:(m(X) -> true) ; X = none), X, [1, none]).
law((M = u, (M:(true -> fail) ; true)), x, [x]).
law((X = (true -> fail), (u:X ; true)), x, [x]).
law(ran(u:(m(X) -> true ; true)), X, [1]).
law(ran((u:(true -> fail) ; true)), x, [x]).
law(ran((u:(m(X) *-> fail) ; X = none)), X, [none]).
law(ran((M = u, (M:(true -> fail) ; true))), x, [x]).

% A goal can contain itself as data only.
law((X = u:X, call(X)), x, raises(type_error(acyclic_term, _))).
law((X = u:X, call((true, X))), x, raises(representation_error(cyclic_term))).
law((X = u:X, \+ X), x, raises(type_error(acyclic_term, _))).
law((X = u:X, assertz((s(_) :- X))), x, raises(representation_error(cyclic_term))).
law((X = (true, u:X), call(X)), x, raises(representation_error(cyclic_term))).
law((X = (true, u:X), call(\+ X)), x, raises(representation_error(cyclic_term))).
law((X = (u:X, true), call(X)), x, raises(representation_error(cyclic_term))).
law((X = u:(true ; X), call(X)), x, raises(representation_error(cyclic_term))).
law((X = (\+ X), call(X)), x, raises(representation_error(cyclic_term))).
law((X = (true ; \+ X), call(u:X)), x, raises(representation_error(cyclic_term))).
law((X = (true, u:X), copy_term(X, Y), call((true, Y))), x, raises(representation_error(cyclic_term))).
law((X = f(X), (true, \+ m(X))), x, [x]).
law((X = f(X), copy_term(X, Y), u:(true, \+ (m(Y), true))), x, [x]).
law((X = f(X), \+ (true, X = 1)), x, [x]).

% The module reaches goals at any depth.
around(right, G, (true, G)).
around(left, G, (G, true)).
around(neither, G, \+ (\+ G)).
around(condition, G, (G -> true ; fail)).
around(alternative, G, (fail ; G)).
around(module, G, user:inner:G).
nest(0, _, G, G) :- !.
nest(N, Kind, G0, G) :- around(Kind, G0, G1), N1 is N-1, nest(N1, Kind, G1, G).
law((around(K, _, _), nest(20000, K, here, G), call(inner:G)), K,
    [right, left, neither, condition, alternative, module]).
law((around(K, _, _), nest(20000, K, here, G), inner:assertz((t :- G)), inner:t,
     retractall(inner:t)), K, [right, left, neither, condition, alternative, module]).
law((nest(3000, right, true, B), ran((m(X), \+ (m(Y), !, B, Y == 2)))), X, [1, 2]).
law((nest(3000, right, true, B), ran((m(X), \+ \+ (m(Y), !, B, Y == 1)))), X, [1, 2]).

% The same if the goals need much memory in between.
busy :- busy(15000, a, _).
busy(0, A, A) :- !.
busy(N, _, A) :- N1 is N-1, busy(N1, f(N, g(N), [N, N1]), A).
u:busy :- user:busy.
law((X = !, \+ (m(Y), busy, X, Y == 2)), x, []).
law((X = !, busy, m(Y), u:(busy, \+ \+ (busy, X))), Y, [1, 2]).
law((X = !, m(Y), busy, u:(true, u:(busy, X))), Y, [1, 2]).
law((X = !, m(Y), $((busy, X))), Y, [1, 2]).
law((M = u, m(Y), busy, M:(m(_), busy, !)), Y, [1]).
law((M = u, busy, \+ (m(Y), busy, M:!, Y == 2)), x, [x]).
law((X = (true -> fail), busy, (u:X ; true)), x, [x]).
law((X = true, busy, u:(X -> fail ; true)), x, []).
law(ran((X = !, \+ (m(Y), busy, X, Y == 2))), x, []).

% A catcher takes a ball if the goals that this wakes succeed. If one fails, the
% ball goes on; if one throws a ball of its own, that one does.
law((freeze(X, fail), catch(throw(b(1)), b(X), true)), x, throws(b(1))).
law((freeze(X, fail), catch(catch(throw(b(1)), b(X), true), b(Y), true), var(X)), Y, [1]).
law((freeze(X, throw(inner)), catch(catch(throw(b(1)), b(X), true), Y, true), var(X)), Y, [inner]).
law((dif(X, 1), catch(catch(throw(b(1)), b(X), true), b(Y), true), var(X)), Y, [1]).
law((dif(X, 2), catch(catch(throw(b(1)), b(X), true), _, fail)), X, [1]).
law((freeze(X, true), catch(throw(b(1)), b(X), true)), X, [1]).
law((freeze(X, m(Y)), catch(throw(b(1)), b(X), true)), Y, [1, 2]).
law((freeze(X, fail), catch(atom_length(_, _), error(X, _), true)), x, raises(instantiation_error)).
law((freeze(X, fail), catch(m(Y), b(X), true)), Y, [1, 2]).
law((freeze(X, X == 2), catch(( m(Y), throw(b(Y)) ), b(X), true)), x, throws(b(1))).

% From some moment on terms can change in place. All this stays as it is.
late((G = (m(X), true, X == 2), put(G, (m(X), !)), call(G)), x, []).
late((G = (m(X), true, X == 1), put(G, (m(X), !)), call(G)), x, [x]).
late((G = (\+ (m(X), true, X == 2)), arg(1, G, A), arg(2, A, B), put(B, !), call(G)), x, [x]).
late((G = u:(m(X), true, X == 2), arg(2, G, A), arg(2, A, B), put(B, !), call(G)), x, []).
late((G = (m(X), put(G, fail), u:(true, !), X == 1), call(G)), x, [x]).
late((G = (m(X), Y = !, put(G, fail), u:(true, Y), X == 2), call(G)), x, [x]).
late((T = t(!), m(X), \+ \+ (busy, put(T, true)), arg(1, T, A), A, X == 2), x, [x]).
assign :-
    Assign =.. [setarg, 1, T, V],
    assertz((put(T, V) :- Assign)),
    forall(late(G, X, L), assertz(law(G, X, L))).

% The empty list is no atom, and no predicate has it as its name.
law(call([]), x, raises(existence_error(procedure, []/0))).
law(call([], a), x, raises(existence_error(procedure, []/1))).
law(call('[]'), x, raises(existence_error(procedure, '[]'/0))).
law((true, []), x, raises(type_error(callable, (true, [])))).
law((fail, \+ []), x, raises(type_error(callable, (fail, \+ [])))).
law(assertz((s(1) :- [])), x, raises(type_error(callable, []))).
law(findall(x, [], _), x, raises(existence_error(procedure, []/0))).
% Where an unknown procedure only fails, these do.
silent(G) :- setup_call_cleanup(set_prolog_flag(quiet:unknown, fail), \+ quiet:G, set_prolog_flag(quiet:unknown, error)).
law(silent(call([])), x, [x]).
law(silent(call([], a)), x, [x]).
law(silent(no_such_goal), x, [x]).
law(catch(silent(call(:, a, b)), error(existence_error(procedure, _), _), true), x, [x]).

:- initialization(( check_laws('goals inside goals'), assign,
                    check_laws('the same while terms change'), halt )).
