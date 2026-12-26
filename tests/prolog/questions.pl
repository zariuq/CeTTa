% What a program asks about its session: flags, operators, predicates and the
% clauses of its text.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic changing/1, other:held/2.
:- op(700, xfx, ===>).
:- op(200, xfy, ===>>).

here(1).
here(2).
here(X) :- X > 2.
changing(a).
other:held(1, 2).
other:shown(X) :- X = 1.
user:several(X) --> [X], several(X).
user:several(_) --> [].
other:elsewhere(X), [X] --> [X].
other:elsewhere(_) --> [].

% The first value of a flag gives its type, or an option does. The type stays,
% whatever comes later.
law((set_prolog_flag(w1, 3), current_prolog_flag(w1, V)), V, [3]).
law((set_prolog_flag(w1, 3), set_prolog_flag(w1, a)), x, raises(type_error(integer, a))).
law((set_prolog_flag(w2, a), set_prolog_flag(w2, true), current_prolog_flag(w2, V)), V, [true]).
law((set_prolog_flag(w2, a), set_prolog_flag(w2, 3)), x, raises(type_error(atom, 3))).
law((set_prolog_flag(w3, on), current_prolog_flag(w3, V)), V, [true]).
law((set_prolog_flag(w3, on), set_prolog_flag(w3, 0), current_prolog_flag(w3, V)), V, [false]).
law((set_prolog_flag(w3, on), set_prolog_flag(w3, 2)), x, raises(type_error(bool, 2))).
law((set_prolog_flag(w4, 1.5), set_prolog_flag(w4, 2), current_prolog_flag(w4, V)), V, [2.0]).
law((set_prolog_flag(w5, f(x)), set_prolog_flag(w5, g(_, a)), current_prolog_flag(w5, V)), V, [g(_, a)]).
law((set_prolog_flag(w5, f(x)), set_prolog_flag(w5, g(_)), current_prolog_flag(w5, g(V)), V = b,
     current_prolog_flag(w5, g(W))), V-W, [b-_]).
law(set_prolog_flag(w6, f(_)), x, raises(instantiation_error)).
law(set_prolog_flag(w6, _), x, raises(instantiation_error)).
law((set_prolog_flag(w1, 3), set_prolog_flag(w1, f(_))), x, raises(type_error(integer, f(_)))).
law((create_prolog_flag(w7, 1, [type(float)]), current_prolog_flag(w7, V)), V, [1.0]).
law((create_prolog_flag(w8, on, [type(atom)]), current_prolog_flag(w8, V)), V, [on]).
law((create_prolog_flag(w8, on, [type(atom)]), create_prolog_flag(w8, 3, [type(integer)])), x,
    raises(type_error(atom, 3))).
law((create_prolog_flag(w9, a, [type(oneof([a, b]))]), set_prolog_flag(w9, b), current_prolog_flag(w9, V)), V, [b]).
law((create_prolog_flag(w9, a, [type(oneof([a, b]))]), set_prolog_flag(w9, c)), x,
    raises(domain_error(oneof([a, b]), c))).
law(create_prolog_flag(w10, _, []), x, raises(instantiation_error)).
law(create_prolog_flag(w10, f(_), [type(term)]), x, raises(instantiation_error)).
law(create_prolog_flag(w10, f(_), [type(integer)]), x, raises(type_error(integer, f(_)))).

% keep(true) leaves a value that has the type which is declared now.
law((create_prolog_flag(k1, 1, []), create_prolog_flag(k1, 2, [keep(true)]), current_prolog_flag(k1, V)), V, [1]).
law((create_prolog_flag(k1, 1, []), create_prolog_flag(k1, 2, [keep = false]), current_prolog_flag(k1, V)), V, [2]).
law((create_prolog_flag(k2, 1, []), create_prolog_flag(k2, 2, [keep(true), type(float)]), current_prolog_flag(k2, V)),
    V, [1.0]).
law((create_prolog_flag(k3, 1, []), create_prolog_flag(k3, a, [keep(true), type(atom)]), current_prolog_flag(k3, V),
     set_prolog_flag(k3, b)), V, [a]).
law((catch(create_prolog_flag(fixed, 1, [access(read_only)]), _, true), set_prolog_flag(fixed, 2)), x,
    raises(permission_error(modify, flag, fixed))).
law((catch(create_prolog_flag(fixed, 1, [access = read_only]), _, true),
     create_prolog_flag(fixed, 2, [keep(true)])), x, raises(permission_error(modify, flag, fixed))).
law(create_prolog_flag(k4, 1, [access(open)]), x, raises(domain_error(prolog_flag_access, open))).
law(create_prolog_flag(k4, 1, [access(3)]), x, raises(type_error(atom, 3))).
law(create_prolog_flag(k4, 1, [access(_)]), x, raises(instantiation_error)).
law(create_prolog_flag(k4, 1, [type(list)]), x, raises(domain_error(prolog_flag_type, list))).
law(create_prolog_flag(k4, 1, [type(oneof([1]))]), x, raises(type_error(atom, 1))).
law(create_prolog_flag(k4, 1, [keep(maybe)]), x, raises(type_error(bool, maybe))).
law(create_prolog_flag(k4, 1, ["type"]), x, raises(type_error(option, "type"))).
law(create_prolog_flag(k4, 1, [type(a, b)]), x, raises(type_error(option, type(a, b)))).
law(create_prolog_flag(k4, 1, [_]), x, raises(instantiation_error)).
law(create_prolog_flag(k4, 1, [keep(true)|_]), x, raises(instantiation_error)).
law(create_prolog_flag(k4, 1, [keep(true)|a]), x, raises(type_error(list, a))).
law((create_prolog_flag(k5, 1, [unknown(a), unknown, unknown = b]), current_prolog_flag(k5, V)), V, [1]).

% Flags belong to no module.
law((set_prolog_flag(other:m1, 1), current_prolog_flag(m1, V)), V, [1]).
law((set_prolog_flag(m1, 1), current_prolog_flag(a:b:m1, V)), V, [1]).
law((create_prolog_flag(other:m2, 1, []), current_prolog_flag(m2, V)), V, [1]).
law(set_prolog_flag(_:m1, 1), x, raises(type_error(atom, _:m1))).
law(current_prolog_flag(3:m1, _), x, raises(type_error(atom, 3:m1))).
law(current_prolog_flag(other:f(x), _), x, raises(type_error(atom, f(x)))).
law(current_prolog_flag(no_such_flag, _), x, []).
law(current_prolog_flag(3, _), x, raises(type_error(atom, 3))).

% Those of the engine.
law(set_prolog_flag(bounded, _), x, raises(permission_error(modify, flag, bounded))).
law(set_prolog_flag(double_quotes, _), x, raises(instantiation_error)).
law(set_prolog_flag(double_quotes, 3), x, raises(type_error(atom, 3))).
law(set_prolog_flag(double_quotes, words), x, raises(domain_error(double_quotes, words))).
law(( set_prolog_flag(optimise, 1), current_prolog_flag(optimise, V), current_prolog_flag(optimise, on),
      \+ current_prolog_flag(optimise, 0), set_prolog_flag(optimise, off) ), V, [true]).
law(current_prolog_flag(optimise, maybe), x, raises(type_error(bool, maybe))).
law((create_prolog_flag(optimise, true, []), current_prolog_flag(optimise, V), set_prolog_flag(optimise, false)), V, [true]).
law(( set_prolog_flag(emulated_dialect, yap), current_prolog_flag(emulated_dialect, V),
      set_prolog_flag(emulated_dialect, swi) ), V, [yap]).
law(set_prolog_flag(dialect, yap), x, raises(permission_error(modify, flag, dialect))).

% Operators.
law(current_op(P, T, ===>), P-T, [700-xfx]).
law(current_op(P, T, other:(===>)), P-T, [700-xfx]).
law((current_op(200, xfy, O), O == (===>>)), O, [===>>]).
law(current_op(_, _, []), x, []).
law(current_op(_, _, 3), x, raises(type_error(atom, 3))).
law(current_op(0, _, is), x, raises(domain_error(operator_priority, 0))).
law(current_op(1201, _, is), x, raises(domain_error(operator_priority, 1201))).
law(current_op(a, _, is), x, raises(type_error(integer, a))).
law(current_op(2147483648, _, is), x, raises(representation_error(int(2147483648)))).
law(current_op(_, prefix, is), x, raises(domain_error(operator_specifier, prefix))).
law(current_op(_, [], is), x, raises(domain_error(operator_specifier, []))).
law(op(100000000000000000000, xfx, ===>), x, raises(representation_error(int(100000000000000000000)))).
law(op(700, xfx, [===>|x]), x, raises(type_error(list, x))).
law(op(700, xfx, [===>|_]), x, raises(instantiation_error)).

% Predicates.
law((current_predicate(here/N)), N, [1]).
law(current_predicate(here/1), x, [x]).
law(current_predicate(here/2), x, []).
law(current_predicate(user:here/N), N, [1]).
law(current_predicate(other:here/1), x, [x]).
law(current_predicate(other:here/_), x, []).
law(current_predicate(nowhere_at_all:here/1), x, []).
law(current_predicate(a:b:other:held/N), N, [2]).
law(current_predicate(M:held/2), M, [other]).
law((findall(N, current_predicate(other:N/_), L), sort(L, S)), S, [[elsewhere, held, shown]]).
law(current_predicate(several//N), N, [1]).
law(current_predicate(other:elsewhere//1), x, [x]).
law(current_predicate(other:N//1), N, [elsewhere]).
law(current_predicate(here//_), x, []).
law(current_predicate(other:here), x, raises(type_error(predicate_indicator, other:here))).
law(current_predicate(here/a), x, raises(type_error(predicate_indicator, here/a))).
law(current_predicate(here/(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law((current_predicate(changing, H), \+ H = other:_), H, [changing(_)]).
law(abolish(here/100000), x, raises(representation_error(max_procedure_arity))).
% Constructing a term, calling it and extending it have distinct bounds.
wide(T) :- current_prolog_flag(max_procedure_arity, Max), N is Max+1, functor(T,broad,N).
law((wide(T), callable(T), functor(T,broad,N), current_prolog_flag(max_procedure_arity,M),
     N =:= M+1), ok, [ok]).
law((wide(T), call(T)), x, raises(representation_error(max_procedure_arity))).
law((wide(T), call(user:T,1)), x, raises(representation_error(max_procedure_arity))).
law((current_prolog_flag(max_procedure_arity,M), N is M-2, functor(T,broad,N),
     call(T,a,b,c)), x, raises(representation_error(max_procedure_arity))).
law((wide(T), assertz(T)), x, raises(representation_error(max_procedure_arity))).
law((wide(T), assertz((broad_body :- fail,T))), x, raises(representation_error(max_procedure_arity))).
law((wide(T), retractall(T)), x, raises(representation_error(max_procedure_arity))).
law((wide(T), clause(T,_)), x, raises(representation_error(max_procedure_arity))).
law((current_prolog_flag(max_procedure_arity,M), functor(T,broad,M),
     setup_call_cleanup(assertz(T,Ref), once(call(T)), erase(Ref))), ok, [ok]).
law(abolish(here/3000000000), x, raises(representation_error(int(3000000000)))).
law(abolish(here/(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law(abolish(atom_length/2), x, raises(permission_error(modify, static_procedure, atom_length/2))).

% The head of a grammar rule can name its module.
law(phrase(several(X), [a, a], R), X-R, [a-[], a-[a], _-[a, a]]).
law((predicate_property(several(_, _, _), implementation_module(M))), M, [user]).
law(phrase(other:elsewhere(X), [a], R), X-R, [a-[a], _-[a]]).

% Clauses.
law((nth_clause(here(_), N, C), clause(H, B, C)), N-(H :- B),
    [1-(here(1) :- true), 2-(here(2) :- true), 3-(here(X) :- X > 2)]).
law((nth_clause(here(_), 2, C), nth_clause(P, N, C)), P-N, [here(_)-2]).
law((nth_clause(here(_), 2, C), nth_clause(here(_), N, C)), N, [2]).
law(nth_clause(here(_), 4, _), x, []).
law(nth_clause(here(_), 0, _), x, []).
law((nth_clause(other:held(_, _), N, C), clause(other:H, B, C)), N-H-B, [1-held(1, 2)-true]).
law(nth_clause(_, _, _), x, raises(instantiation_error)).
law((nth_clause(here(_), 1, C), clause_property(C, line_count(N)), clause_property(C, fact)), N, [9]).
law((nth_clause(here(_), 3, C), findall(P, (member(P, [fact, erased]), clause_property(C, P)), L)), L, [[]]).
law((nth_clause(here(_), 3, C), clause_property(C, predicate(PI))), PI, [user:here/1]).
law((nth_clause(here(_), 1, C), clause_property(C, file(F)), clause_property(C, source(F)), source_file(here(_), F)),
    x, [x]).
law((assertz(changing(b), C), findall(P, (member(P, [fact, file(_), line_count(_), erased]), clause_property(C, P)), L),
     erase(C), findall(P, (member(P, [fact, erased]), clause_property(C, P)), K)), L-K, [[fact]-[fact, erased]]).

% A head that names a module finds a clause by its reference only if that
% module inherits from the clause's. A bare head is the clause's own, whatever
% the module; a free one gets the module's name if it is not that of the caller.
found(Head, R) :- once(clause(Head, true, R)).
law((found(user:changing(_), R), clause(other:H, true, R)), H, [changing(a)]).
law((found(user:changing(_), R), other:clause(H, true, R)), H, [user:changing(a)]).
law((found(other:held(_, _), R), clause(user:_, true, R)), x, []).
law((found(other:held(_, _), R), clause(third:_, true, R)), x, []).
law((found(other:held(_, _), R), clause(third:held(_, _), true, R)), x, []).
law((found(other:held(_, _), R), clause(held(X, _), true, R)), X, [1]).
law((found(other:held(_, _), R), clause(H, true, R)), H, [other:held(1, 2)]).
law((found(other:held(_, _), R), third:clause(M:H, true, R)), M-H, [other-held(1, 2)]).
law((found(user:changing(_), R), clause(system:_, true, R)), x, []).
law((found(other:held(_, _), R), nth_clause(P, N, R)), P-N, [(other:held(_, _))-1]).
law((found(user:changing(_), R), other:nth_clause(P, N, R)), P-N, [(user:changing(_))-1]).
law((found(other:held(_, _), R), nth_clause(user:_, _, R)), x, []).
law((found(other:held(_, _), R), nth_clause(held(_, _), N, R)), N, [1]).
law((found(other:held(_, _), R), nth_clause(held(_, _), 2, R)), x, []).

% Properties.
law((predicate_property(here(_), P), memberchk(P, [dynamic, static, number_of_clauses(_), number_of_rules(_)])), P,
    [static, number_of_clauses(3), number_of_rules(1)]).
law((predicate_property(changing(_), P), memberchk(P, [dynamic, static, number_of_clauses(_), number_of_rules(_)])), P,
    [dynamic, number_of_clauses(1), number_of_rules(0)]).
law((member(P, [built_in, system, foreign, static, dynamic, iso]), predicate_property(atom_length(_, _), P)), P,
    [built_in, foreign, static, iso]).
law(predicate_property(system:rational(_), imported_from(M)), M, []).
law(predicate_property(user:rational(_), imported_from(M)), M, [system]).
law(predicate_property(user:rational(_), implementation_module(M)), M, [system]).
law(predicate_property(system:rational(_), implementation_module(M)), M, [system]).
law(predicate_property(no_such(_), _), x, []).
law(predicate_property(other:no_such(_), _), x, []).
law((predicate_property(M:held(_, _), dynamic)), M, [other]).
law(predicate_property(other:held(_, _), number_of_clauses(N)), N, [1]).


% Whether a library has a predicate can be asked without loading it. What its
% clauses are like cannot.
asked(P) :- \+ current_module(heaps), predicate_property(user:empty_heap(_), P).
law((asked(visible), \+ current_module(heaps)), x, [x]).
law((asked(implementation_module(M)), \+ current_module(heaps)), M, [heaps]).
law((once(asked(autoload(F))), file_base_name(F, B), \+ current_module(heaps)), B, [heaps]).
law((member(P, [undefined, built_in, iso]), asked(P)), x, []).
law(\+ current_module(heaps), x, [x]).
law((asked(static), current_module(heaps)), x, [x]).
law((predicate_property(user:no_such_thing(_), P), member(P, [visible, autoload(_), undefined])), x, []).

law(current_prolog_flag(char_conversion, V), V, [false]).
law(set_prolog_flag(char_conversion, maybe), x, raises(type_error(bool, maybe))).

:- initialization((check_laws('questions about a program'), halt)).
