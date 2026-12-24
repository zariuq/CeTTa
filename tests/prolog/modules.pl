% Modules: where a goal finds its definition, and what belongs to a module.
:- use_module(laws).
:- use_module(library(lists), [append/3 as joined, last/2]).
:- discontiguous law/3.
:- dynamic one:p/1, two:p/1, one:q/1, three:only/1.
:- meta_predicate one:run(0), one:each(?, :), one:plain(?).

one:p(1).
two:p(2).
one:q(a).
three:only(3).
one:run(G) :- call(G).
one:each(X, M:Y) :- X = M/Y.
one:plain(X) :- call(X).
p(user).

law(one:p(X), X, [1]).
law(two:p(X), X, [2]).
law(two:run(p(X)), X, raises(existence_error(procedure, two:run/1))).
law(one:run(p(X)), X, [1]).
law(one:run(two:p(X)), X, [2]).
law(one:each(X, y), X, [one/y]).
law(one:each(X, two:y), X, [two/y]).
law(one:each(X, three:two:y), X, [two/y]).
law(one:plain(p(X)), X, [user]).
law(@(p(X), two), X, [user]).
law(@(two:p(X), one), X, [2]).
law(@(context_module(M), two), M, [two]).
law(two:context_module(M), M, [two]).
law(two:(p(X), context_module(M)), X-M, [2-two]).
law(@(_, two), x, raises(instantiation_error)).
law(@(true, _), x, raises(instantiation_error)).
law(@(true, 1), x, raises(type_error(module, 1))).
law(joined([a], [b], L), L, [[a, b]]).
law(last([1, 2], X), X, [2]).
law(append([a], [b], L), L, [[a, b]]).
law(four:append([a], [b], L), L, [[a, b]]).
law(four:nosuch(1), x, raises(existence_error(procedure, four:nosuch/1))).
law(_:p(1), x, raises(instantiation_error)).
law(1:p(1), x, raises(type_error(atom, 1))).

law(strip_module(one:two:t, M, T), M/T, [two/t]).
law(strip_module(t, M, T), M/T, [user/t]).
law(strip_module(one:_, M, T), M/T, [one/_]).
law(strip_module(_:t, _, T), T, [_:t]).
law(strip_module(1:t, _, T), T, [1:t]).
law((strip_module(X, M, T), T == X), M, [user]).

law((add_import_module(five, one, start), five:q(X)), X, [a]).
law((add_import_module(five, one, start), import_module(five, M)), M, [one, user]).
law((add_import_module(five2, one, start), delete_import_module(five2, one), five2:q(_)), x,
    raises(existence_error(procedure, five2:q/1))).
law((delete_import_module(nosuch, one)), x, []).
law(import_module(one, M), M, [user]).
law((add_import_module(six, seven, end), add_import_module(seven, six, end)), x,
    raises(permission_error(add_import, module, seven))).
law((@(import(three:only/1), eight), eight:only(X)), X, [3]).
law((nine:import(three:only/1), nine:only(X)), X, [3]).
law((nine:import(three:only/1), predicate_property(nine:only(_), imported_from(M))), M, [three]).
law(import(nosuch_predicate), x, [x]).
law(import(_), x, raises(instantiation_error)).

law((set_module(ten:class(library)), module_property(ten, class(C))), C, [library]).
law(set_module(ten:class(nosuch)), x, raises(domain_error(module_class, nosuch))).
law(set_module(ten:nosuch(1)), x, raises(domain_error(module_property, nosuch(1)))).
law(set_module(ten:_), x, raises(instantiation_error)).
law((set_module(eleven:base(one)), eleven:q(X)), X, [a]).
law((set_module(eleven:base(one)), findall(M, import_module(eleven, M), L)), L, [[one]]).
law((current_module(one)), x, [x]).
law((current_module(nosuch_module)), x, []).
law(current_module(1), x, []).
law(module_property(one, class(C)), C, [user]).
law(module_property(one, exports(L)), L, [[]]).
law(module_property(lists, class(C)), C, [library]).
law((module_property(lists, exports(L)), memberchk(append/3, L)), x, [x]).
law(module_property(nosuch_module, class(_)), x, []).
law(module_property(one, nosuch(_)), x, []).
law((@(export(only/1), three), module_property(three, exports(L))), L, [[only/1]]).

law(current_op(P, T, one:(===>)), P-T, []).
law((op(700, xfx, one:(===>)), current_op(P, T, one:(===>))), P-T, [700-xfx]).

law((one:assertz(r(1)), one:r(X)), X, [1]).
law((assertz(one:s(1)), one:s(X)), X, [1]).
law((assertz((one:t(X) :- p(X))), clause(one:t(_), B)), B, [user:p(_)]).
law((assertz((one:t2(X) :- p(X))), one:t2(X)), X, [user]).
law((assertz(one:(t3(X) :- p(X))), one:t3(X)), X, [1]).
law((assertz(two:t4), findall(M, (member(M, [one, two]), catch(M:t4, _, fail)), L)), L, [[two]]).
law(assertz(1:s(1)), x, raises(type_error(module, 1))).
law(assertz(_:s(1)), x, raises(instantiation_error)).
law((retract(one:q(X)), assertz(one:q(X))), X, [a]).
law(predicate_property(one:run(_), meta_predicate(H)), H, [run(0)]).
law(predicate_property(one:p(_), dynamic), x, [x]).
law(predicate_property(one:p(_), number_of_clauses(N)), N, [1]).
law((current_predicate(one:p/N)), N, [1]).
law((current_predicate(run, one:H)), H, [run(_)]).
law((current_predicate(three:P/1), P == only), x, [x]).

law((b_setval(v, 1), one:b_getval(v, X)), X, [1]).
law((findall(X, (member(M, [one, two]), M:p(X)), L)), L, [[1, 2]]).
law(forall(one:p(X), integer(X)), x, [x]).
law((one:findall(X, p(X), L)), L, [[1]]).
law((one:maplist([X, Y]>>(p(Z), Y is X+Z), [1, 2], L)), L, [[2, 3]]).
law(two:maplist(p, [2, 2]), x, [x]).
law((one:catch(p(X), _, true)), X, [1]).
law((one:(p(X) -> true ; X = none)), X, [1]).
law((one:(\+ p(2))), x, [x]).

:- initialization(( check_laws(modules), halt )).
