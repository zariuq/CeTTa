% The compounds of a term as they are in memory: the automaton of a term, the
% least term, and the parts that repeat.
:- use_module(laws).
:- discontiguous law/3.

law(term_automaton(f(g(a),X,g(X)), A), A, [automaton(f(2,4,3),g(5),g(4),X,a)]).
law((G = g(a), term_automaton(f(G,h(G),g(a)), A)), A, [automaton(f(2,3,4),g(5),h(2),g(5),a)]).
law((X = f(X,b), term_automaton(X, A)), A, [automaton(f(1,2),b)]).
law(term_automaton(a, A), A, [automaton(a)]).
law((X = f(f(X)), term_minimal(X, M), M == X, M = f(Y), same_term(Y, M)), x, [x]).
law((term_minimal(f(g(A),h(g(A))), M), M = f(X,h(Y)), same_term(X, Y)), M, [f(g(A),h(g(A)))]).
law(term_minimal(f(a), f(b)), x, []).
law(term_factorized(f(g(a),g(a)), S, B, []), S-B, [f(X,X)-[X=g(a)]]).
law(term_factorized(f(g(a),g(a)), S, B, [minimal(false)]), S-B, [f(g(a),g(a))-[]]).
law(term_factorized(f(g(a),g(a)), S, B), S-B, [f(X,X)-[X=g(a)]]).
law(term_factorized(f('$VAR'(1),'$VAR'(1)), S, B), S-B, [f('$VAR'(1),'$VAR'(1))-[]]).
law((X = f(X), term_factorized(X, S, B)), S-B, [Y-[Y=f(Y)]]).
law((G = g(a), term_factorized(f(G,G), S, B, [minimal(false)])), S-B, [f(X,X)-[X=g(a)]]).
law(term_factorized(f('$VAR'(1),'$VAR'(1)), S, B, []), S-B, [f('$VAR'(1),'$VAR'(1))-[]]).
law(term_factorized(f('$VAR'(1),'$VAR'(1)), S, B, [dollar_var(false)]), S-B, [f(X,X)-[X='$VAR'(1)]]).
law((X = f(X), term_factorized(X, S, B, [])), S-B, [Y-[Y=f(Y)]]).
law((D = [a,b|D], term_factorized([c|D], S, B, [])), S-B, [[c|X]-[X=[a,b|X]]]).
law(term_factorized(f(h(g(a),g(a)),h(g(a),g(a)),g(a)), S, B, []), S-B, [f(X,X,Y)-[X=h(Y,Y),Y=g(a)]]).
law(term_factorized(f(c(b(a)),b(a),c(b(a))), S, B, []), S-B, [f(X,Y,X)-[X=c(Y),Y=b(a)]]).
law((member(O, [[minimal(1)], [minimal=off], [minimal(true),minimal(false)], [other(1)], _{minimal:0}]),
     term_factorized(f(g(a),g(a)), _, B, O), length(B, N)), N, [1, 0, 0, 1, 0]).
law(term_factorized(a, _, _, [minimal(2)]), x, raises(type_error(bool, 2))).
law(term_factorized(a, _, _, [minimal(_)]), x, raises(instantiation_error)).
law(term_factorized(a, _, _, [1]), x, raises(type_error(option, 1))).
law(term_factorized(a, _, _, [minimal(true)|x]), x, raises(type_error(list, x))).
law(term_factorized(a, _, _, _), x, raises(instantiation_error)).

% library(terms) exports these names of the system
law(( use_module(library(terms), [term_factorized/4, term_hash/4, term_variables/3]), term_variables(f(X, Y, X), Vs, [z]) ), Vs, [[X, Y, z]]).
law(( use_module(library(terms)), module_property(terms, exports(PIs)),
      subtract([term_factorized/3, term_factorized/4, term_hash/2, term_hash/4, term_variables/3], PIs, Missing) ), Missing, [[]]).
law(terms:term_factorized(f(g(1), g(1)), T, L, [minimal(true)]), T-L, [f(X, X)-[X=g(1)]]).

:- initialization(( check_laws(term_graphs), halt )).
