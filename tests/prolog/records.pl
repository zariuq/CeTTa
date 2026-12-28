% The recorded database, references of clauses, flags, and changes of the
% program while it runs.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic fact/1, rule/2, empty/0, many/1.
fact(a). fact(b). fact(c).
rule(X, Y) :- fact(X), Y = X.
rule(_, none).
static(1).
:- dynamic saved_handle/1.

law(setup_call_cleanup(open_null_stream(S),
    (set_stream(S,encoding(octet)),catch(fast_write(S,pair(X,X,S)),
        error(permission_error(fast_serialize,blob,C),_),C==S)),
    close(S)),ok,[ok]).

fresh(Key) :- forall(recorded(Key, _, R), erase(R)).
law((fresh(k), recordz(k, 1), recordz(k, 2), recorda(k, 0), findall(X, recorded(k, X), L)), L, [[0, 1, 2]]).
law((fresh(k), recordz(k, f(X, _, X)), recorded(k, T)), T, [f(A, _, A)]).
law((fresh(k), recordz(k, 1, R), recorded(K, 1, R)), K, [k]).
law((fresh(k), recordz(k, 1, R), instance(R, T)), T, [1]).
law((fresh(k), recordz(k, 1, R), erase(R), \+ recorded(k, _)), x, [x]).
% A reference owns the saved graph. Every read installs fresh instances
% of the same restrictions, including those reachable through a cycle.
law(( dif(X,ban), recorda(limited,pair(X,X),R), garbage_collect_clauses,
      recorded(limited,pair(A,B),R), A==B, A\==X, \+ A=ban, A=ok,
      instance(R,pair(C,C)), \+ C=ban, C=other, var(X), erase(R) ), A-C, [ok-other]).
law(( T=loop(T,X),dif(X,ban),recordz(loop,T,R),garbage_collect,
      recorded(loop,F,R), F=loop(F,Y), \+ Y=ban,Y=ok,var(X),erase(R) ), Y,[ok]).
law((fresh(f(_)), recordz(f(a), 1), recorded(f(b), X)), X, [1]).
law((fresh(f(_)), recordz(f(a), 1), recorded(K, X), K = f(_)), K-X, [f(_)-1]).
law((fresh(3), recordz(3, x), recorded(3, X)), X, [x]).
law((fresh([]), recordz([], x), recorded([], X)), X, [x]).
law(recordz(_, x), x, raises(instantiation_error)).
law(recordz(1.5, x), x, raises(type_error(key, 1.5))).
law(recordz("s", x), x, raises(type_error(key, "s"))).
law((recordz(k, 1, r)), x, raises(uninstantiation_error(r))).
law((fresh(j1), fresh(j2), recordz(j1, 1), recordz(j2, 1),
     findall(K, (current_key(K), memberchk(K, [j1, j2])), L0), msort(L0, L)), L,
    [[j1, j2]]).
law((fresh(j1), \+ current_key(j1)), x, [x]).

law((nth_clause(fact(_), N, R), clause(fact(X), true, R)), N-X, [1-a, 2-b, 3-c]).
law((nth_clause(fact(_), 2, R), clause(H, B, R)), H-B, [fact(b)-true]).
law((nth_clause(fact(_), 2, R), nth_clause(H, N, R)), H-N, [fact(_)-2]).
law(nth_clause(fact(_), 4, _), x, []).
law(nth_clause(fact(_), 0, _), x, []).
law(nth_clause(_, 1, _), x, raises(instantiation_error)).
law(nth_clause(1, 1, _), x, raises(type_error(callable, 1))).
law((nth_clause(rule(_, _), 1, R), clause_property(R, fact)), x, []).
law((nth_clause(rule(_, _), 2, R), clause_property(R, fact)), x, [x]).
law((nth_clause(rule(_, _), 1, R), clause_property(R, predicate(P))), P, [user:rule/2]).
law((clause(rule(_, _), _, R), clause(H, B, R)), H-B, [rule(A, B)-(fact(A), B=A), rule(_, none)-true]).
law((assertz(many(1), R), clause(H, true, R), erase(R), \+ many(1)), H, [many(1)]).
law((assertz(many(1), R), erase(R), clause(_, _, R)), x, []).
law((nth_clause(static(_), 1, R), catch(erase(R), error(E, _), true), E =.. [N, A, T|_]), [N, A, T],
    [[permission_error, clause, erase]]).
law(erase(_), x, raises(instantiation_error)).
law(erase(foo), x, raises(type_error(db_reference, foo))).
law(instance(foo, _), x, raises(type_error(db_reference, foo))).

retry(L) :- retractall(many(_)), forall(member(X, L), assertz(many(X))).
law((retry([1, 2, 3]), findall(X, (many(X), assertz(many(9))), L)), L, [[1, 2, 3]]).
law((retry([1, 2, 3]), findall(X, (many(X), retractall(many(_))), L)), L, [[1, 2, 3]]).
law((retry([1, 2, 3]), findall(X, (retract(many(X)), assertz(many(9))), L)), L, [[1, 2, 3]]).
law((retry([1, 2, 3]), asserta(many(0)), findall(X, many(X), L)), L, [[0, 1, 2, 3]]).
law((retry([1, 2, 3]), once(retract(many(_))), findall(X, many(X), L)), L, [[2, 3]]).
law((retry([f(_), 1]), retract(many(f(a))), findall(X, many(X), L)), L, [[1]]).
law((retry([1]), abolish(many/1), catch(findall(X, many(X), L), error(E, _), L = E)), L,
    [existence_error(procedure, many/1)]).
law((assert(new1(1)), new1(X)), X, [1]).
law((assert(new2(1), R), clause(new2(X), true, R)), X, [1]).
law((dynamic([new3/1, new4/0]), findall(x, (new3(_) ; new4), L)), L, [[]]).
law((dynamic([new5/1], [incremental(false)]), findall(x, new5(_), L)), L, [[]]).
law(dynamic(foo), x, raises(type_error(predicate_indicator, foo))).
law(dynamic(foo/a), x, raises(type_error(integer, a))).
law(dynamic(foo/(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law(dynamic(atom_length/2), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law(assertz((foo :- 1)), x, raises(type_error(callable, 1))).
law(assertz((1 :- foo)), x, raises(type_error(callable, 1))).
law(assertz(_), x, raises(instantiation_error)).
law(assertz((atom_length(_, _) :- true)), x,
    raises(permission_error(modify, static_procedure, atom_length/2))).
law(clause(fact(_), 3), x, []).
law(clause(fact(_), "x"), x, []).
law(clause(atom_length(_, _), 3), x, raises(permission_error(access, private_procedure, atom_length/2))).
law(clause(1:fact(_), _), x, []).
law(clause(_:fact(_), _), x, []).
law(clause(3, _), x, raises(type_error(callable, 3))).
law(clause(_, _), x, raises(instantiation_error)).
law(retract(1:fact(_)), x, raises(type_error(module, 1))).
law(retract((user:1:fact(_) :- true)), x, raises(type_error(module, 1))).
law(retract(_:fact(_)), x, raises(instantiation_error)).
law(retractall(1:fact(_)), x, [x]).
law(retractall(_:fact(_)), x, [x]).
law(assertz(1:fact(d)), x, raises(type_error(module, 1))).
law(assertz((user:1:fact(d) :- true)), x, raises(type_error(module, 1))).
law(findall(X, fact(X), L), L, [[a, b, c]]).
law(retract(static(1)), x, raises(permission_error(modify, static_procedure, static/1))).
law(retract((atom_length(_, _) :- true)), x,
    raises(permission_error(modify, static_procedure, atom_length/2))).
law(retract((nosuch_predicate :- true)), x, []).
law((retractall(new6(_)), new6(_)), x, []).
law(retractall(static(_)), x, raises(permission_error(modify, static_procedure, static/1))).
law(retractall(_), x, raises(instantiation_error)).
law(retractall(1), x, raises(type_error(callable, 1))).
law(abolish(foo/a), x, raises(type_error(integer, a))).
law(abolish(nosuch_predicate/3), x, [x]).
law(abolish(atom_length/2), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law((dynamic(many3/1), copy_predicate_clauses(fact/1, many3/1), findall(X, many3(X), L)), L, [[a, b, c]]).
law(copy_predicate_clauses(nosuch_predicate/1, many3/1), x, [x]).

law((set_flag(f1, 1), get_flag(f1, X)), X, [1]).
law(get_flag(never_set, X), X, [0]).
law((set_flag(f1, 1), flag(f1, Old, Old+1), get_flag(f1, New)), Old-New, [1-2]).
law((set_flag(f1, a), get_flag(f1, X)), X, [a]).
law(set_flag(f1, f(x)), x, raises(type_error(flag_value, f(x)))).
law(set_flag(_, 1), x, raises(instantiation_error)).
law((set_flag(f1, 1), flag(f1, _, foo)), x, [x]).
law((set_flag(f1, 2), flag(f1, X, X*1.5), get_flag(f1, Y)), Y, [3.0]).

% Local snapshots preserve the sharing inside each result. A new
% observation receives its own variables, attributes and mutable places.
trip(X,Y) :- '$fast_record'(X,H), integer(H), '$fast_recorded'(H,Y).
law(trip(f(X,X),Y), X-Y, [_-f(B,B)]).
law(( '$fast_record'(pair(X,X),H), '$fast_recorded'(H,P), '$fast_recorded'(H,Q) ),
    X-P-Q, [_-pair(A,A)-pair(B,B)]).
law(( '$fast_record'(a,H), '$fast_record'(a,K), H \== K ), yes, [yes]).
law(( '$fast_record'(a,H), '$fast_recorded'(H,b) ), yes, []).
law('$fast_record'(a,foo), yes, []).
law('$fast_recorded'(_,_), no, raises(instantiation_error)).
law('$fast_recorded'(foo,_), no, raises(type_error(address,foo))).
law(( X=f(X), trip(X,Y), Y=f(Z), same_term(Y,Z) ), cycle, [cycle]).
law(( freeze(X,Y=awake), trip(X-Y,A-B), A=go, var(X), var(Y) ), B, [awake]).
law(( F=f(a), '$fast_record'(F,H), setarg(1,F,b), '$fast_recorded'(H,G),
      setarg(1,G,c), '$fast_recorded'(H,K) ), F-G-K, [f(b)-f(c)-f(a)]).
law(( '$fast_record'(f(7),H), copy_term(H,S), garbage_collect,
      '$fast_recorded'(S,X) ), X, [f(7)]).
law(( '$fast_record'(q(9),H), trip(H,S), garbage_collect, '$fast_recorded'(S,X) ), X, [q(9)]).
law(( '$fast_record'(b(8),H), assertz(saved_handle(H)), garbage_collect,
      retract(saved_handle(S)), '$fast_recorded'(S,X) ), X, [b(8)]).
law(( '$fast_record'(t(11),H), findall(H,true,[S]), garbage_collect,
      '$fast_recorded'(S,X) ), X, [t(11)]).
law(( '$fast_record'(f(12),H), catch(throw(H),S,true), garbage_collect,
      '$fast_recorded'(S,X) ), X, [f(12)]).
law(( '$fast_record'(payload,H), member(S,[H]), garbage_collect,
      '$fast_recorded'(S,X) ), X, [payload]).
law(( '$fast_record'(f(7),H), nth0(0,[H],S), '$fast_recorded'(S,X) ), X, [f(7)]).
law(( '$fast_record'(f(7),H), select(S,[H],[]), '$fast_recorded'(S,X) ), X, [f(7)]).
law(( F = p(3.14,1r3,1267650600228229401496703205376, "λ"), trip(F,G), F == G ),
    exact, [exact]).

% A fact may hold a term of any depth.
deep(0, x) :- !.
deep(N, f(T)) :- M is N-1, deep(M, T).
law((numlist(1, 200000, L), retry([L]), many(X), X == L, length(X, N)), N, [200000]).
law((deep(200000, T), retry([T, 1]), many(X), X == T), yes, [yes]).
law((deep(200000, T), retry([1, T]), many(T)), yes, [yes]).
law((deep(200000, T), retry([T]), clause(many(X), true), X == T), yes, [yes]).
law((deep(200000, T), retry([T]), retract(many(X)), X == T, \+ many(_)), yes, [yes]).
law((deep(200000, T), retry([T, 1]), retractall(many(f(_))), findall(X, many(X), L)), L, [[1]]).
% A declaration may name as many predicates in one term.
names(0, N, N) :- !.
names(K, N, (N, T)) :- M is K-1, names(M, N, T).
law((names(200000, new6/1, T), dynamic(T), findall(x, new6(_), L)), L, [[]]).
law((names(300, new7/1, T), table(T), \+ predicate_property(new7(_), dynamic)), yes, [yes]).
law((dynamic((new8/0, [new9/0, (user:new10/0, new11/0)])), findall(x, (new8 ; new9 ; new10 ; new11), L)), L, [[]]).
:- initialization(( check_laws(records), halt )).
