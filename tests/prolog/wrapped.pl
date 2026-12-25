% Wrapped predicates.
:- use_module(laws).
:- use_module(library(prolog_wrap)).
:- discontiguous law/3.
:- dynamic pair/2, said/1, fact/1, kept/1, none/0.
pair(1, a).
pair(2, b).
fact(1).
fact(2).
count(0) :- !.
count(N) :- M is N-1, count(M).
elsewhere:own(1).
elsewhere:own(X) :- elsewhere:more(X).
elsewhere:more(2).
elsewhere:say(X) :- assertz(said(elsewhere(X))).

say(X) :- assertz(said(X)).
% what was said while the answers of a goal were computed
heard(Template, Goal, Answers-Said) :-
    retractall(said(_)), findall(Template, Goal, Answers), findall(X, said(X), Said).
wrap(Head, Name, Wrapped, Body) :- '$wrap_predicate'(Head, Name, _, Wrapped, Body).
bare(PI) :- ( unwrap_predicate(PI, _) -> bare(PI) ; true ).
layers(Head, Names) :- '$wrapped_predicate'(Head, Pairs), findall(N, member(N-_, Pairs), Names).

% The wrapper runs in place of the predicate, the closure leads to its clauses.
law((wrap(pair(X, _), w, W, (say(in(X)), W, say(out(X)))), heard(P-Q, pair(P, Q), L), heard(Q, pair(2, Q), M), heard(Q, pair(3, Q), N), bare(pair/2)), [L, M, N], [[[1-a, 2-b]-[in(_), out(1), out(2)], [b]-[in(2), out(2)], []-[in(3)]]]).
law((wrap(count(N), w, W, (say(N), W)), heard(x, count(3), L), bare(count/1), heard(x, count(3), M)), L-M, [[x]-[3, 2, 1, 0]-([x]-[])]).
law((wrap(none, w, W, ( W -> true ; say(none) )), heard(x, none, L), assertz(none), heard(x, none, M), retract(none), bare(none/0)), L-M, [[x]-[none]-([x]-[])]).

% A cut is local to the wrapper, choices and exceptions go through.
law((wrap(fact(_), w, W, (W, !)), findall(X, fact(X), L), bare(fact/1), findall(X, fact(X), M)), L-M, [[1]-[1, 2]]).
law((wrap(fact(X), w, W, (W, X > 1)), findall(X, fact(X), L), bare(fact/1)), L, [[2]]).
law((wrap(fact(X), w, W, ( W ; X = more )), findall(X, fact(X), L), bare(fact/1)), L, [[1, 2, more]]).
law((wrap(fact(X), w, W, (W, throw(seen(X)))), catch(fact(_), seen(X), true), bare(fact/1)), X, [1]).
law((wrap(fact(X), w, W, (catch(W, _, true), say(X))), heard(X, catch(( fact(X), throw(out) ), out, true), L), bare(fact/1)), L, [[_]-[1]]).
law((wrap(fact(X), w, _, X = instead), findall(X, fact(X), L), bare(fact/1)), L, [[instead]]).

% However it is called: as a goal of a clause, by call/N, from another module, by findall/3.
law((wrap(fact(X), w, W, (W, say(X))), G = fact(1), heard(x, ( G, call(fact, 1), user:fact(1), other_module:fact(1), once(fact(1)), \+ \+ fact(1) ), L), bare(fact/1)), L, [[x]-[1, 1, 1, 1, 1, 1]]).
law((wrap(elsewhere:own(X), w, W, (say(X), W)), heard(X, elsewhere:own(X), L), bare(elsewhere:own/1)), L, [[1, 2]-[_]]).
law((wrap(elsewhere:own(X), w, W, elsewhere:(say(X), W)), heard(X, elsewhere:own(X), L), bare(elsewhere:own/1)), L, [[1, 2]-[elsewhere(_)]]).
law((wrap(elsewhere:own(X), w, W, (say(X), W)), heard(X, elsewhere:more(X), L), heard(X, elsewhere:own(X), M), bare(elsewhere:own/1), heard(X, elsewhere:own(X), N)), [L, M, N], [[[2]-[], [1, 2]-[_], [1, 2]-[]]]).

% Several wrappers: the last one is the outermost, a new body keeps the place.
law((wrap(fact(_), a, W, (say(a), W)), wrap(fact(_), b, V, (say(b), V)), wrap(fact(_), c, U, (say(c), U)), heard(x, fact(1), L), layers(fact(_), N), wrap(fact(_), b, T, (say(new), T)), heard(x, fact(1), M), layers(fact(_), O), bare(fact/1)), [L, N, M, O], [[[x]-[c, b, a], [c, b, a], [x]-[c, new, a], [c, b, a]]]).
law((wrap(fact(_), a, W, (say(a), W)), wrap(fact(_), b, V, (say(b), V)), wrap(fact(_), c, U, (say(c), U)), unwrap_predicate(fact/1, b), heard(x, fact(1), L), unwrap_predicate(fact/1, a), heard(x, fact(1), M), unwrap_predicate(fact/1, c), heard(x, fact(1), N)), [L, M, N], [[[x]-[c, a], [x]-[c], [x]-[]]]).
law((wrap(fact(_), a, W, (say(a), W)), wrap(fact(_), b, V, (say(b), V)), unwrap_predicate(fact/1, b), heard(x, fact(1), L), bare(fact/1)), L, [[x]-[a]]).
law((wrap(fact(_), a, _, true), wrap(fact(_), b, _, true), wrap(fact(_), c, _, true), findall(N, unwrap_predicate(fact/1, N), L), layers(fact(_), M), bare(fact/1)), L-M, [[c]-[b, a]]).
law((wrap(fact(_), a, W, (say(a), W)), unwrap_predicate(fact/1, a), wrap(fact(_), b, V, (say(b), V)), wrap(fact(_), a, U, (say(again), U)), heard(x, fact(1), L), bare(fact/1)), L, [[x]-[again, b]]).
law((wrap(fact(_), a, _, true), wrap(fact(_), b, _, true), predicate_property(fact(_), wrapped(L)), bare(fact/1)), L, [[b, a]]).
law((wrap(fact(_), w, _, true), bare(fact/1), predicate_property(fact(_), wrapped(L))), L, []).

% The clauses of the predicate are its own, whatever wraps it.
law((wrap(fact(_), w, _, fail), findall(X, clause(fact(X), true), L), predicate_property(fact(_), number_of_clauses(N)), findall(X, fact(X), M), bare(fact/1)), [L, N, M], [[[1, 2], 2, []]]).
law((wrap(fact(_), w, W, (W, say(w))), assertz(fact(3)), retract(fact(1)), heard(X, fact(X), L), asserta(fact(1)), retract(fact(3)), bare(fact/1), findall(X, fact(X), M)), L-M, [[2, 3]-[w, w]-[1, 2]]).
law((wrap(later(X), w, W, (say(X), W)), assertz(later(1)), heard(X, later(X), L), bare(later/1), heard(X, later(X), M)), L-M, [[1]-[_]-([1]-[])]).

% A closure is a goal like any other, also after its wrapper is gone.
law((wrap(fact(_), w, call(C), true), findall(X, ( C = G, arg(1, G, X), G ), L), bare(fact/1)), L, [[1, 2]]).
law((wrap(fact(_), w, call(C), true), compound_name_arguments(C, F, _), findall(X, call(F, X), L), bare(fact/1)), L, [[1, 2]]).
law((wrap(fact(_), a, W, (say(a), W)), wrap(fact(_), b, call(C), true), C =.. [F|_], heard(X, call(F, X), L), unwrap_predicate(fact/1, a), heard(X, call(F, X), M), bare(fact/1), heard(X, call(F, X), N)), [L, M, N], [[[1, 2]-[a], [1, 2]-[], [1, 2]-[]]]).
law((wrap(fact(_), a, W, (say(a), W)), wrap(fact(_), b, V, (say(b), V)), '$wrapped_implementation'(fact(X), a, G), heard(X, G, L), '$wrapped_implementation'(fact(X), b, H), heard(X, H, M), bare(fact/1)), L-M, [[1, 2]-[]-([1, 2]-[a])]).
law('$wrapped_implementation'(fact(_), w, _), x, []).
law((wrap(fact(_), w, _, true), \+ '$wrapped_implementation'(fact(_), v, _), \+ '$wrapped_implementation'(fact(_), w, no), bare(fact/1)), x, [x]).

% A wrapper is a clause with a reference.
law((wrap(fact(X), w, _, (say(X), say(end))), '$wrapped_predicate'(fact(_), [w-R]), clause(H, _, R), H =.. [_|L], length(L, N), bare(fact/1)), N, [1]).
law('$wrapped_predicate'(fact(_), _), x, []).
law('$wrapped_predicate'(no_such_one(_), _), x, []).

% What a wrapper changes while it runs.
law((wrap(fact(_), w, W, (W, say(old), wrap(fact(_), w, V, (V, say(new))))), heard(X, fact(X), L), heard(X, fact(X), M), bare(fact/1)), L-M, [[1, 2]-[old, old]-([1, 2]-[new, new])]).

% Taking away what is not there fails.
law(unwrap_predicate(fact/1, w), x, []).
law(unwrap_predicate(no_such_one/1, _), x, []).
law((wrap(fact(_), w, _, true), ( unwrap_predicate(fact/1, v) -> A = yes ; A = no ), ( unwrap_predicate(fact/1, 1) -> B = yes ; B = no ), ( unwrap_predicate(fact/2, w) -> C = yes ; C = no ), bare(fact/1)), [A, B, C], [[no, no, no]]).
law(unwrap_predicate(_, w), x, raises(instantiation_error)).
law(unwrap_predicate(1, w), x, raises(type_error(predicate_indicator, 1))).
law(unwrap_predicate(fact/a, w), x, raises(type_error(integer, a))).
law(unwrap_predicate(1/1, w), x, raises(type_error(atom, 1))).
law(unwrap_predicate(user:fact, w), x, []).

% What cannot be wrapped, and stays as it was.
law(wrap(_, w, _, true), x, raises(instantiation_error)).
law(wrap(1, w, _, true), x, raises(type_error(compound, 1))).
law(wrap(fact(1), w, _, true), x, raises(domain_error(most_general_term, fact(1)))).
law(wrap(pair(X, X), w, _, true), x, raises(domain_error(most_general_term, pair(Ax, Ax)))).
law(wrap(fact(_), _, _, true), x, raises(instantiation_error)).
law(wrap(fact(_), 1, _, true), x, raises(type_error(atom, 1))).
law(wrap(fact(_), "w", _, true), x, raises(type_error(atom, "w"))).
law(wrap(fact(_), w, _, _), x, raises(instantiation_error)).
law(wrap(fact(_), w, _, 1), x, raises(type_error(callable, 1))).
law(wrap(fact(_), w, _, (true, 1)), x, raises(type_error(callable, (true, 1)))).
law(wrap(fact(_), w, no, true), x, []).
law(wrap(fact(X), w, call(X), true), x, raises(representation_error(cyclic_term))).
law(wrap(atom_length(_, _), w, _, true), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law(wrap(call(_), w, _, true), x, raises(permission_error(modify, static_procedure, call/1))).
law(wrap((_, _), w, _, true), x, raises(permission_error(modify, static_procedure, (',')/2))).
law(wrap(is(_, _), w, _, true), x, raises(permission_error(modify, static_procedure, (is)/2))).
law(layers(fact(_), L), L, []).

% library(prolog_wrap): the same with the body as a goal, and what is around a
% predicate can be read. Wrapped stands for the call of what is under a wrapper.
around(Head, L) :- findall(N-(W^B), current_predicate_wrapper(Head, N, W, B), L).
law((wrap_predicate(fact(X), w, W, ( W, say(X) )), heard(Y, fact(Y), L), bare(fact/1), heard(Y, fact(Y), M)), L-M, [[1, 2]-[1, 2]-([1, 2]-[])]).
law((wrap_predicate(fact(X), a, V, ( say(X), V )), wrap_predicate(fact(X), b, W, ( W, X > 1 )), around(fact(_), L), bare(fact/1)), L,
    [[b-(W^(W, X > 1)), a-(V^(say(_), V))]]).
law((wrap_predicate(fact(X), w, W, ( W, X > 1 )), around(fact(7), L), around(user:fact(_), M), around(fact(_, _), N), bare(fact/1)), [L, M, N],
    [[[w-(W^(W, 7 > 1))], [w-(V^(V, _ > 1))], []]]).
law((wrap_predicate(fact(X), w, W, ( once(W), findall(X, W, [_|_]), \+ \+ W ; X = W )), around(fact(_), L), bare(fact/1)), L,
    [[w-(W^( once(W), findall(X, W, [_|_]), \+ \+ W ; X = W ))]]).
law((wrap_predicate(fact(X), w, W, ( W, X > 1 )), findall(Y, ( current_predicate_wrapper(fact(Y), w, G, B), G = member(Y, [0, 5, 6]), call(B) ), L), bare(fact/1)), L, [[5, 6]]).
law((wrap_predicate(elsewhere:own(X), w, W, elsewhere:( W, more(X) )), around(elsewhere:own(_), L), findall(Y, elsewhere:own(Y), M), bare(elsewhere:own/1)), L-M, [[w-(W^( W, more(_) ))]-[2]]).
law((wrap_predicate(fact(_), a, _, true), wrap_predicate(fact(_), b, _, true), once(current_predicate_wrapper(fact(_), N, _, _)), findall(x, current_predicate_wrapper(fact(_), a, _, _), L), findall(x, current_predicate_wrapper(fact(_), c, _, _), M), bare(fact/1)), [N, L, M], [[b, [x], []]]).
law((wrap_predicate(fact(_), a, _, true), wrap_predicate(fact(_), a, _, fail), around(fact(_), L), findall(X, fact(X), M), bare(fact/1)), L-M, [[a-(_^fail)]-[]]).
law((wrap_predicate(fact(_), [], W, W), around(fact(_), L), unwrap_predicate(fact/1, [])), L, [[[]-(W^W)]]).
law((wrap_predicate(fact(_), w, no, true) ; around(fact(_), L)), L, [[]]).
law(current_predicate_wrapper(_, _, _, _), x, raises(instantiation_error)).
law(current_predicate_wrapper(elsewhere:_, _, _, _), x, raises(instantiation_error)).
law(current_predicate_wrapper(1, _, _, _), x, raises(type_error(callable, 1))).
law(wrap_predicate(_, w, _, true), x, raises(instantiation_error)).
law(wrap_predicate(1, w, _, true), x, raises(type_error(compound, 1))).
law(wrap_predicate(fact(1), w, _, true), x, raises(domain_error(most_general_term, fact(1)))).
law(wrap_predicate(fact(_), _, _, true), x, raises(instantiation_error)).
law(wrap_predicate(fact(_), 1, _, true), x, raises(type_error(atom, 1))).
law(wrap_predicate(fact(_), w, _, _), x, raises(instantiation_error)).
law(wrap_predicate(fact(_), w, _, 1), x, raises(type_error(callable, 1))).

:- initialization(( check_laws(wrapped), halt )).
