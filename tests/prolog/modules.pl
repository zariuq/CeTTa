% Modules: where a goal finds its definition, and what belongs to a module.
:- use_module(laws).
:- use_module(library(lists), [append/3 as joined, last/2]).
:- discontiguous law/3.
:- dynamic one:p/1, two:p/1, one:q/1, three:only/1, one:alone/1.
:- meta_predicate one:run(0), one:each(?, :), one:plain(?).
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, heard/1.

% The warnings of import/1 are collected. That module/1 makes a module is not shown.
user:message_hook(import_private(M, P), warning, _) :- assertz(heard(M-P)).
user:message_hook(no_current_module(_), warning, _).

one:p(1).
two:p(2).
one:q(a).
three:only(3).
one:alone(1).
one:run(G) :- call(G).
one:each(X, M:Y) :- X = M/Y.
one:plain(X) :- call(X).
p(user).
both(user).
low:view(1).
low:both(low).
mid:view(1, 2).
top:view(1, 2, 3).
system:everywhere(1).
:- add_import_module(low, mid, start), add_import_module(mid, top, start).

arities(M, Name, Sorted) :- findall(A, M:current_predicate(Name/A), L), msort(L, Sorted).
why(G, Why) :- catch(( G, Why = none ), error(_, context(_, Why)), true).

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
law(strip_module(one:two:1:x, M, P), M-P, [two-(1:x)]).
law((strip_module(one:V:x, M, P),var(V),P==V:x), M, [one]).
law(two:strip_module(f(X), M, P), M-P-X, [two-f(A)-A]).
law((X=f(X),strip_module(one:X,M,T),T==X),M,[one]).
law((X=m:X,catch(strip_module(one:X,_,_),error(type_error(acyclic_term,C),_),C==X)),
    ok,[ok]).
:- meta_predicate qualified(:).
qualified(_).
law((X=m:X,catch(qualified(X),error(type_error(acyclic_term,C),_),C==X),nonvar(C)),
    ok,[ok]).
law((X=f(X),qualified(one:two:X)),ok,[ok]).
law((X=m:X,catch(call(qualified(X)),error(type_error(acyclic_term,C),_),C==X),nonvar(C)),
    ok,[ok]).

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
law(import([]), x, [x]).
% The module of the goal imports, whatever module the predicates name.
law((ima:import(one:alone/1), ima:alone(X)), X, [1]).
law((imb:import(one:alone/1), alone(_)), x, raises(existence_error(procedure, alone/1))).
law((@(import(one:alone/1), imc), imc:alone(X)), X, [1]).
law((@(imd:import(one:alone/1), imk), imk:alone(X)), X, [1]).
law((@(imd:import(one:alone/1), imk), imd:alone(_)), x,
    raises(existence_error(procedure, imd:alone/1))).
law((ime:import(one:alone(_)), ime:alone(X)), X, [1]).
law((one:import(alone/1), one:alone(X)), X, [1]).
law((one:import(one:alone/1), predicate_property(one:alone(_), imported_from(_))), x, []).
law((imf:assertz(own(1)), imf:import(own/1), imf:own(X)), X, [1]).
law(imh:import(foo/a), x, raises(type_error(integer, a))).
law(imh:import(one:foo/(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law((imi:import(three:only/1), imi:import(one:alone/1), imi:export((only/1, alone/1, other//0)),
     module_property(imi, exports(L)), msort(L, S)), S, [[alone/1, only/1, other/2]]).
law(export([p/1]), x, raises(type_error(predicate_indicator, [p/1]))).
law(export(p), x, raises(type_error(predicate_indicator, p))).
law((imj:export(imk:q/1), module_property(imk, exports(L))), L, [[q/1]]).
% Predicates of the system are there in every module and belong to none.
law((sya:import(two:atom_length/2), sya:atom_length(abc, N)), N, [3]).
law((syb:assertz(own(1)), syb:export(atom_length/2), module_property(syb, exports(L))), L, [[]]).
law((syb:export((own/1, atom_length/2)), module_property(syb, exports(L))), L, [[own/1]]).
law('$set_source_module'(M, M), M, [user]).
law(context_module(M), M, [user]).
law(context_module(one:_), x, []).
law(one:context_module(two), x, []).
law((one:call(context_module, M)), M, [one]).
law((one:maplist(context_module, [M, N])), M-N, [one-one]).
law((one:findall(M, context_module(M), L)), L, [[one]]).
law((assertz((one:here(M) :- context_module(M))), one:here(M)), M, [user]).
law((assertz(one:(here2(M) :- context_module(M))), one:here2(M)), M, [one]).
law((assertz(one:(here3(M) :- context_module(M))), @(here3(M), one)), M,
    raises(existence_error(procedure, here3/1))).
law((assertz(one:(here4(M) :- context_module(M))), @(one:here4(M), two)), M, [one]).
:- module_transparent explicit:place/1, explicit:nested/1.
explicit:place(M) :- context_module(M).
:- assertz(explicit:(nested(M) :- garbage_collect, place(M))).
law(@(explicit:place(M), elsewhere), M, [elsewhere]).
law((M=explicit, @(M:place(C), elsewhere)), C, [elsewhere]).
law(@((explicit:place(X),explicit:place(Y)), elsewhere), X-Y, [elsewhere-elsewhere]).
law(@(call(explicit:place(C)), elsewhere), C, [explicit]).
law(@(explicit:nested(C), elsewhere), C, [elsewhere]).
law(call((M=elsewhere,@(_:place(_),M))), x, raises(instantiation_error)).

law((dynamic(dya:(a/1, b//0)), dya:assertz(b(1, 2)), dya:b(X, _)), X, [1]).
law((dynamic([dyb:a/1, dyc:b/1]), \+ dyb:a(_), \+ dyc:b(_)), x, [x]).
law((dyd:dynamic([a/1, dye:b/1]), \+ dyd:a(_), \+ dye:b(_)), x, [x]).
law(dynamic([]), x, [x]).
law(dynamic(foo), x, raises(type_error(predicate_indicator, foo))).
law(dynamic(foo/a), x, raises(type_error(integer, a))).
law(dynamic(foo/_), x, raises(instantiation_error)).
law(dynamic(1/1), x, raises(type_error(atom, 1))).
law(dynamic((dyf:a/1, foo/(-1))), x, raises(domain_error(not_less_than_zero, -1))).
law((mea:assertz(each(1, 2, 3)), meta_predicate(mea:each(0, :, ?)),
     predicate_property(mea:each(_, _, _), meta_predicate(H))), H, [each(0, :, ?)]).
law((meb:assertz(a(1)), mec:assertz(b(1)), meb:meta_predicate((a(^), mec:b(//))),
     predicate_property(meb:a(_), meta_predicate(H)),
     predicate_property(mec:b(_), meta_predicate(I))), H-I, [a(^)-b(//)]).
law(meta_predicate(med:a(foo)), x, raises(domain_error(meta_argument_specifier, foo))).
law(meta_predicate(med:a(10)), x, raises(domain_error(meta_argument_specifier, 10))).
law(meta_predicate(med:a(_)), x, raises(instantiation_error)).
law(meta_predicate(1), x, raises(type_error(callable, 1))).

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
law((meta_predicate(temp_runner(0)), \+ current_predicate(temp_runner/1),
     assertz(temp_runner(_)), predicate_property(temp_runner(_),meta_predicate(temp_runner(0))),
     abolish(temp_runner/1),assertz(temp_runner(_)),
     \+ predicate_property(temp_runner(_),meta_predicate(_)),abolish(temp_runner/1)),ok,[ok]).
law(predicate_property(one:p(_), dynamic), x, [x]).
law(predicate_property(one:p(_), number_of_clauses(N)), N, [1]).
law((current_predicate(one:p/N)), N, [1]).
% Without a module the question goes to the module that asks and to those that it
% inherits from. With one it is about that one, and any means each.
law(arities(low, view, L), L, [[1, 2, 3]]).
law(arities(mid, view, L), L, [[2, 3]]).
law(arities(top, view, L), L, [[3]]).
law(arities(unheard_of, view, L), L, [[]]).
law(arities(low, both, L), L, [[1, 1]]).
law(arities(low, p, L), L, [[1]]).
law(arities(low, char_type, L), L, [[2]]).
law(arities(system, p, L), L, [[]]).
law((findall(N, low:current_predicate(mid:view/N), L)), L, [[2]]).
law((low:current_predicate(view/3)), x, [x]).
law((top:current_predicate(view/1)), x, []).
law((unheard_of:current_predicate(p/1)), x, [x]).
law((low:call(current_predicate(view/N)), N > 2), N, [3]).
law((low:maplist(current_predicate, [view/N]), N > 2), N, [3]).
law((@(current_predicate(view/N), low), N > 2), N, [3]).
law((findall(M, current_predicate(M:view/_), L), msort(L, S)), S, [[low, mid, top]]).
law((findall(N, current_predicate(char_type/N), L)), L, [[2]]).
law((findall(N, current_predicate(system:char_type/N), L)), L, [[2]]).
law((findall(N, current_predicate(user:char_type/N), L)), L, [[]]).
law((findall(M/N, current_predicate(M:char_type/N), L)), L, [[system/2]]).
law((findall(N, low:current_predicate(N, system:char_type(_, _)), L)), L, [[char_type]]).
% One answer, too, after a built-in from a library has been used.
law((system:exists_source(library(lists)), findall(N, current_predicate(system:exists_source/N), L), msort(L, S)), S,
    [[1, 2]]).

% What is defined in system is seen everywhere, until a module has its own.
law(everywhere(X), X, [1]).
law(two:everywhere(X), X, [1]).
law(four:call(everywhere, X), X, [1]).
law((two:current_predicate(everywhere/N)), N, [1]).
law((predicate_property(everywhere(_), imported_from(M))), M, [system]).
law((assertz(system:known(1)), known(X)), X, [1]).
law((assertz(system:hidden(1)), assertz(hidden(2)), hidden(X)), X, [2]).
law((assertz(system:hidden2(1)), assertz(hidden2(2)), system:hidden2(X)), X, [1]).
law((assertz(system:hidden3(1)), assertz(three:hidden3(2)), hidden3(X), three:hidden3(Y)), X-Y, [1-2]).
law((dynamic(system:nothing/1), nothing(_)), x, []).

% The end of an import leaves the predicate alone, and an error names where it
% should be defined.
law((assertz(giver1:g(1)), giver1:export(giver1:g/1), taker1:import(giver1:g/1), abolish(taker1:g/1),
     giver1:g(X)), X, [1]).
law((assertz(giver2:g2(1)), giver2:export(giver2:g2/1), taker2:import(giver2:g2/1), abolish(taker2:g2/1),
     taker2:g2(_)), x, raises(existence_error(procedure, taker2:g2/1))).
law((assertz(giver3:g(1)), giver3:export(giver3:g/1), taker3:import(giver3:g/1), abolish(taker3:g/1),
     assertz(taker3:g(2)), giver3:g(X), taker3:g(Y)), X-Y, [1-2]).
law((assertz(giver4:g4(1)), giver4:export(giver4:g4/1), taker4:import(giver4:g4/1), abolish(giver4:g4/1),
     taker4:g4(_)), x, raises(existence_error(procedure, giver4:g4/1))).
law((assertz(giver5:g(1)), giver5:export(giver5:g/1), assertz(taker5:g(1)),
     why(taker5:import(giver5:g/1), W)), W, ['name clash']).
law((assertz(giver6:g(1)), giver6:export(giver6:g/1), assertz(giver7:g(1)), giver7:export(giver7:g/1),
     taker6:import(giver6:g/1), why(taker6:import(giver7:g/1), W)), W, [already_from(giver6)]).

% The import of what nobody defines, or no longer, gives way to another one.
law((giver8:export(giver8:g/1), taker8:import(giver8:g/1), assertz(giver9:g(9)), giver9:export(giver9:g/1),
     taker8:import(giver9:g/1), taker8:g(X)), X, [9]).
law((assertz(giver10:g(10)), giver10:export(giver10:g/1), taker10:import(giver10:g/1), abolish(giver10:g/1),
     assertz(giver11:g(11)), giver11:export(giver11:g/1), taker10:import(giver11:g/1), taker10:g(X)), X, [11]).
law((dynamic(giver12:g/1), giver12:export(giver12:g/1), taker12:import(giver12:g/1), assertz(giver13:g(13)),
     giver13:export(giver13:g/1), why(taker12:import(giver13:g/1), W)), W, [already_from(giver12)]).

% A predicate is exported by the module that says so, not by one that imports it.
law((assertz(giver14:g(1)), giver14:export(giver14:g/1), taker14:import(giver14:g/1), member(M, [giver14, taker14]),
     predicate_property(M:g(_), exported)), M, [giver14]).
law((assertz(giver15:g(1)), giver15:export(giver15:g/1), taker15:import(giver15:g/1), taker15:export(taker15:g/1),
     member(M, [giver15, taker15]), predicate_property(M:g(_), exported)), M, [giver15, taker15]).
law((current_predicate(run, one:H)), H, [run(_)]).
law((current_predicate(three:P/1), P == only), x, [x]).

% What is defined in module system is seen from everywhere, also by clauses that
% are older.
early(X) :- given_later(X).
early_once(X) :- once(given_later(X)).
one:early(X) :- given_later(X).
law((assertz(system:given_later(1)), member(G, [early(X), early_once(X), one:early(X), given_later(X), two:given_later(X)]), G),
     X, [1, 1, 1, 1, 1]).

% The flag unknown belongs to a module. One that has not set it has the value of
% the modules that it inherits from.
unknown(Module, Flag, What) :-
    current_prolog_flag(Module:unknown, Flag),
    catch(( Module:nowhere(1) -> What = yes ; What = no ), error(existence_error(_, PI), _), What = PI).
law((unknown(user, F, W), unknown(flag1, F1, W1)), [F, W, F1, W1], [[error, nowhere/1, error, flag1:nowhere/1]]).
law((set_prolog_flag(flag2:unknown, fail), unknown(flag2, F, W), unknown(user, F1, W1)), [F, W, F1, W1], [[fail, no, error, nowhere/1]]).
law((add_import_module(flag3, flag2, start), unknown(flag3, F, W)), F-W, [fail-no]).
law((set_prolog_flag(unknown, fail), unknown(user, F, W), unknown(flag4, F1, W1), set_prolog_flag(flag5:unknown, error),
     unknown(flag5, F2, W2), set_prolog_flag(unknown, error), unknown(flag4, F3, W3)), [F, W, F1, W1, F2, W2, F3, W3],
    [[fail, no, fail, no, error, flag5:nowhere/1, error, flag4:nowhere/1]]).
law(set_prolog_flag(system:unknown, fail), x, raises(permission_error(modify, flag, unknown))).
law((set_prolog_flag(unknown, fail), catch(system:nowhere(1), error(E, _), true), set_prolog_flag(unknown, error)), E,
    [existence_error(procedure, system:nowhere/1)]).

law((b_setval(v, 1), one:b_getval(v, X)), X, [1]).
law((findall(X, (member(M, [one, two]), M:p(X)), L)), L, [[1, 2]]).
law(forall(one:p(X), integer(X)), x, [x]).
law((one:findall(X, p(X), L)), L, [[1]]).
law((one:maplist([X, Y]>>(p(Z), Y is X+Z), [1, 2], L)), L, [[2, 3]]).
law(two:maplist(p, [2, 2]), x, [x]).
law((one:catch(p(X), _, true)), X, [1]).
law((one:(p(X) -> true ; X = none)), X, [1]).
law((one:(\+ p(2))), x, [x]).

% import/1 gives also what its module does not export, with a warning: the module that
% imports and the predicate, which has no module if it is one of user.
outcome(Goal, R) :-
    catch(( Goal -> R = yes ; R = no ), error(E, C),
          ( C = context(_, Why), nonvar(Why) -> R = E/Why ; R = E )).
heard(Goal, R, Ms) :- retractall(heard(_)), outcome(Goal, R), findall(M, retract(heard(M)), Ms).
law((assertz(pra:a(1)), assertz(pra:b(1)), pra:export(pra:b/1), member(G, [prb:import(pra:a/1),
     prb:import(pra:a/1), prb:import(pra:b/1), prb:import(user:p/1), import(pra:a/1),
     prc:import(prb:a/1), prc:import(pra:none/1), prc:import(user:none/1), prc:import(prc:a/1),
     prc:import(a/1)]), heard(G, R, Ms)), G-R-Ms,
    [(prb:import(pra:a/1))-yes-[prb-(pra:a/1)], (prb:import(pra:a/1))-yes-[],
     (prb:import(pra:b/1))-yes-[], (prb:import(user:p/1))-yes-[prb-p/1],
     import(pra:a/1)-yes-[user-(pra:a/1)], (prc:import(prb:a/1))-yes-[prc-(pra:a/1)],
     (prc:import(pra:none/1))-yes-[prc-(pra:none/1)], (prc:import(user:none/1))-yes-[],
     (prc:import(prc:a/1))-yes-[], (prc:import(a/1))-yes-[]]).
law((member(G, [prf:import(pra:b(_)), prf:import(pra:a(_)), prf:import(pra:c)]),
     heard(G, R, Ms)), G-R-Ms,
    [(prf:import(pra:b(_)))-yes-[], (prf:import(pra:a(_)))-yes-[prf-(pra:a/1)],
     (prf:import(pra:c))-yes-[prf-(pra:c/0)]]).
law((assertz(prg:k(1)), assertz(prh:k(2)), assertz(pri:k(3)), member(G, [pri:import(prg:k/1),
     prj:import(prg:k/1), prj:import(prh:k/1), prj:import(prj:k/1), pri:import(pri:k/1), prj:k(X),
     pri:k(X)]), heard(G, R, Ms)), G-R-Ms,
    [(pri:import(prg:k/1))-permission_error(import_into(pri), procedure, prg:k/1)/'name clash'-[],
     (prj:import(prg:k/1))-yes-[prj-(prg:k/1)],
     (prj:import(prh:k/1))-permission_error(import_into(prj), procedure, prh:k/1)/already_from(prg)-[],
     (prj:import(prj:k/1))-yes-[], (pri:import(pri:k/1))-yes-[], (prj:k(1))-yes-[], (pri:k(3))-yes-[]]).
law((member(G, [prk:import(lists:append/3), prk:import(system:append/3), prk:import(lists:no_list/7)]),
     heard(G, R, Ms)), G-R-Ms,
    [(prk:import(lists:append/3))-yes-[],
     (prk:import(system:append/3))-permission_error(import_into(prk), procedure, system:append/3)/already_from(lists)-[],
     (prk:import(lists:no_list/7))-yes-[prk-(lists:no_list/7)]]).
law((member(G, [prl:import(_), prl:import(one:p/_), prl:import(one:1), prl:import(one:p/x),
     prl:import(one:"p"/1), prl:import(one:p//0)]), outcome(G, R)), G-R,
    [(prl:import(_))-instantiation_error, (prl:import(one:p/_))-instantiation_error,
     (prl:import(one:1))-type_error(predicate_indicator, 1),
     (prl:import(one:p/x))-type_error(integer, x), (prl:import(one:"p"/1))-type_error(atom, "p"),
     (prl:import(one:p//0))-yes]).

% A module whose name begins with $ belongs to the system.
about(M, Class, Bases) :- module_property(M, class(Class)), findall(B, import_module(M, B), Bases).
law((assertz('$mod_a':x(1)), about('$mod_a', C, Bs)), C-Bs, [system-[system]]).
law((assertz('$mod_b':x(1)), '$mod_b':assertz(y(1)), '$mod_b':y(X), about('$mod_b', C, Bs)), X-C-Bs,
    [1-system-[system]]).
law((dynamic('$mod_c':x/1), about('$mod_c', C, Bs)), C-Bs, [system-[system]]).
law((assertz(mod_d:x(1)), about(mod_d, C, Bs)), C-Bs, [user-[user]]).
law((add_import_module('$mod_e', one, start), about('$mod_e', C, Bs)), C-Bs, [system-[one, system]]).
law((set_module('$mod_f':class(user)), about('$mod_f', C, Bs)), C-Bs, [user-[system]]).
law((assertz(user:only_here(1)), assertz('$mod_g':x(1)), outcome('$mod_g':only_here(_), R)), R,
    [existence_error(procedure, '$mod_g':only_here/1)]).
law((member(M, ['$', '$$', '$1', 'a$', ' $', '']), assertz(M:x(1)), about(M, C, Bs)), M-C-Bs,
    [($)-system-[system], $$ - system-[system], '$1'-system-[system], 'a$'-user-[user],
     ' $'-user-[user], ''-user-[user]]).

% Lists of declarations: what is before a wrong end is declared.
declared(Goal, R, Ds) :-
    outcome(Goal, R),
    findall(N/A, ( member(N/A, [dl1/1, dl2/2, dl3/3]), functor(H, N, A), predicate_property(H, dynamic) ), Ds),
    forall(member(D, Ds), abolish(D)).
law((member(G, [dynamic([dl1/1|x]), dynamic([dl1/1, dl2/2|dl3/3]), dynamic([dl1/1, foo, dl2/2]),
     dynamic((dl1/1, dl2/2, foo)), dynamic([]), dynamic([dl1/1, [dl2/2, dl3/3]]),
     dynamic([(dl1/1, dl2/2), dl3/3]), dynamic(([dl1/1, dl2/2], dl3/3)), dynamic([user:dl1/1]),
     dynamic(user:[dl1/1, dl2/2|x]), dynamic(dl1/x), dynamic(dl1/(-1)), dynamic(1/1), dynamic(dl1/_),
     dynamic(_/1), dynamic(1), dynamic(foo), dynamic("ab"), dynamic(dl1//1)]),
     declared(G, R, Ds)), G-R-Ds,
    [(dynamic[dl1/1|x])-type_error(predicate_indicator, x)-[dl1/1],
     (dynamic[dl1/1, dl2/2|dl3/3])-yes-[dl1/1, dl2/2, dl3/3],
     (dynamic[dl1/1, foo, dl2/2])-type_error(predicate_indicator, foo)-[dl1/1],
     (dynamic dl1/1, dl2/2, foo)-type_error(predicate_indicator, foo)-[dl1/1, dl2/2],
     (dynamic[])-yes-[], (dynamic[dl1/1, [dl2/2, dl3/3]])-yes-[dl1/1, dl2/2, dl3/3],
     (dynamic[(dl1/1, dl2/2), dl3/3])-yes-[dl1/1, dl2/2, dl3/3],
     (dynamic[dl1/1, dl2/2], dl3/3)-yes-[dl1/1, dl2/2, dl3/3], (dynamic[user:dl1/1])-yes-[dl1/1],
     (dynamic user:[dl1/1, dl2/2|x])-type_error(predicate_indicator, x)-[dl1/1, dl2/2],
     (dynamic dl1/x)-type_error(integer, x)-[],
     (dynamic dl1/ -1)-domain_error(not_less_than_zero, -1)-[], (dynamic 1/1)-type_error(atom, 1)-[],
     (dynamic dl1/_)-instantiation_error-[], (dynamic _/1)-instantiation_error-[],
     (dynamic 1)-type_error(predicate_indicator, 1)-[],
     (dynamic foo)-type_error(predicate_indicator, foo)-[],
     (dynamic"ab")-type_error(predicate_indicator, "ab")-[], (dynamic dl1//1)-yes-[]]).
law((member(G, [discontiguous([dl1/1|x]), multifile([dl1/1|x]), public([dl1/1|x]), volatile([dl1/1|x]),
     module_transparent([dl1/1|x]), export([dl1/1|x]), thread_local([dl4/1|x]),
     non_terminal([dl1/1|x])]), declared(G, R, _)), G-R,
    [(discontiguous[dl1/1|x])-type_error(predicate_indicator, x),
     (multifile[dl1/1|x])-type_error(predicate_indicator, x),
     (public[dl1/1|x])-type_error(predicate_indicator, x),
     (volatile[dl1/1|x])-type_error(predicate_indicator, x),
     (module_transparent[dl1/1|x])-type_error(predicate_indicator, x),
     export([dl1/1|x])-type_error(predicate_indicator, [dl1/1|x]),
     (thread_local[dl4/1|x])-type_error(predicate_indicator, x),
     non_terminal([dl1/1|x])-type_error(predicate_indicator, x)]).
law((member(G, [dynamic([dl1/1, dl2/2], []), dynamic([dl1/1, foo], []), dynamic([dl1/1], foo),
     dynamic([dl1/1], [foo(1)]), dynamic([dl1/1], _), dynamic(_, [])]), declared(G, R, Ds)), G-R-Ds,
    [dynamic([dl1/1, dl2/2], [])-yes-[dl1/1, dl2/2],
     dynamic([dl1/1, foo], [])-type_error(predicate_indicator, foo)-[dl1/1],
     dynamic([dl1/1], foo)-type_error(list, foo)-[], dynamic([dl1/1], [foo(1)])-yes-[dl1/1],
     dynamic([dl1/1], _)-instantiation_error-[], dynamic(_, [])-instantiation_error-[]]).

% The module of the prompt. One that does not exist is made, with a warning.
prompt_module(M) :- '$current_typein_module'(M).
law((module(never_heard_of), prompt_module(M), module(user), prompt_module(N),
     about(M, C, Bs)), M-N-C-Bs, [never_heard_of-user-user-[user]]).
law((member(M, [_, 1, f(x), "ab", '']), outcome(module(M), R), prompt_module(N), module(user)), M-R-N,
    [_-instantiation_error-user, 1-type_error(atom, 1)-user, f(x)-type_error(atom, f(x))-user,
     "ab"-type_error(atom, "ab")-user, ''-yes-'']).
law((member(M, [_, 1, f(x), "ab"]), outcome('$set_typein_module'(M), R), prompt_module(N),
     module(user)), M-R-N,
    [_-instantiation_error-user, 1-type_error(atom, 1)-user, f(x)-type_error(atom, f(x))-user,
     "ab"-type_error(atom, "ab")-user]).

% Abolishing a definition releases its clauses. The module continues
% to own one reusable entry for that name and arity.
law((set_module(size_probe:program_space(0)), dynamic(size_probe:cell/1),
     module_property(size_probe,program_size(Empty)),
     assertz(size_probe:cell(a)), module_property(size_probe,program_size(Full)),
     Full > Empty, abolish(size_probe:cell/1),
     \+ current_predicate(size_probe:cell/1),
     module_property(size_probe,program_size(Cleared)), Cleared == Empty,
     assertz(size_probe:cell(b)), retractall(size_probe:cell(_)),
     module_property(size_probe,program_size(Again)), Again == Empty), ok, [ok]).

:- initialization(( check_laws(modules), halt )).
