% Clauses as they were written, and which predicates there are.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

:- dynamic d/1, d2/2, none/1, gone/1.
d(1).
d(X) :- X > 1, !, foo(X).
d(_) :- fail.
d2(a, b).
d2(a, c).
a(1).
a(X) :- a(X), c(X).
a(f(Y)) :- c(Y).
c(_).
s(1) :- true.
s(2) :- a(1), c(3).
s(f(X,Y,X)) :- \+ a(Y).
s("str") :- c("s").
z.
clauses_m:e(1).
clauses_m:shared(1).
clauses_m:shared(X) :- c(X).
:- clauses_m:export(shared/1).
:- import(clauses_m:shared/1).

% The head only selects. It is not bound, and the rule is as it was written.
law(rule(d(_), R), R, [d(1), (d(X) :- X > 1, !, foo(X)), (d(_) :- fail)]).
law(rule(d(5), R), R, [(d(X) :- X > 1, !, foo(X)), (d(_) :- fail)]).
law((rule(d(X), R), var(X)), R, [d(1), (d(Y) :- Y > 1, !, foo(Y)), (d(_) :- fail)]).
law(rule(a(f(1)), R), R, [(a(X) :- a(X), c(X)), (a(f(Y)) :- c(Y))]).
law(rule(d2(_, _), R), R, [d2(a, b), d2(a, c)]).
law(rule(s(_), R), R, [s(1), (s(2) :- a(1), c(3)), (s(f(X,Y,X)) :- \+ a(Y)), (s("str") :- c("s"))]).
law(rule(z, R), R, [z]).
law(rule(d(_), d(X)), X, [1]).
law(rule(d(_), (d(1) :- true)), x, []).
law(rule(d(_), (_ :- fail)), x, [x]).
law(rule(clauses_m:e(_), R), R, [e(1)]).
law((rule(shared(_), R), R = shared(_)), R, [shared(1)]).
law((rule(shared(2), _, Ref), clause_property(Ref, predicate(M:_))), M, [clauses_m]).
law(rule(clauses_m:d2(_, _), R), R, [d2(a, b), d2(a, c)]).
law(rule(z(), R), R, [z]).
law((freeze(X, fail), rule(a(X), R)), R, [a(1), (a(Y) :- a(Y), c(Y)), (a(f(Z)) :- c(Z))]).
law((X = f(X), rule(a(X), R)), R, [(a(Y) :- a(Y), c(Y)), (a(f(Z)) :- c(Z))]).
law((member(H, [none(_), gone(_), nosuch(_), clauses_m:nosuch(_), _:d(_), []]), rule(H, _)), x, []).
law(rule(_, _), x, raises(instantiation_error)).
law(rule(clauses_m:_, _), x, raises(instantiation_error)).
law(rule(1, _), x, raises(type_error(callable, 1))).
law(rule("a", _), x, raises(type_error(callable, "a"))).
law(rule(atom_length(_, _), _), x, raises(permission_error(access, private_procedure, atom_length/2))).

% With a reference the head is bound to the one of the clause.
law((clause(a(_), true, Ref), rule(H, R, Ref)), H-R, [a(1)-a(1)]).
law((clause(a(_), _, Ref), rule(a(9), R, Ref)), R, [(a(9) :- a(9), c(9))]).
law((clause(a(_), true, Ref), rule(d(_), _, Ref)), x, []).
law((clause(a(_), true, Ref), rule(1, _, Ref)), x, []).
law((clause(clauses_m:e(_), true, Ref), rule(H, _, Ref)), H, []).
law((clause(clauses_m:e(_), true, Ref), rule(clauses_m:H, _, Ref)), H, [e(1)]).
law((clause(clauses_m:e(_), true, Ref), rule(M:H, _, Ref)), M:H, [clauses_m:e(1)]).
law((rule(d2(_,_), R, Ref), clause(H, true, Ref)), R-H, [d2(a,b)-d2(a,b), d2(a,c)-d2(a,c)]).
law((assertz(gone(1), Ref), erase(Ref), rule(_, _, Ref)), x, []).
law(rule(d(_), _, foo), x, raises(type_error(db_reference, foo))).

% A given head is found as well where it is inherited or comes with a library.
law(current_predicate(N, d2(_,_)), N, [d2]).
law(current_predicate(d2, H), H, [d2(_,_)]).
law(current_predicate(N, none(_)), N, [none]).
law(current_predicate(N, z()), N, [z]).
law(current_predicate(N, nosuch(_)), N, []).
law(current_predicate(N, clauses_m:e(_)), N, [e]).
law(current_predicate(N, clauses_m:d2(_,_)), N, [d2]).
law(current_predicate(N, clauses_m:atom_length(_,_)), N, [atom_length]).
law(current_predicate(N, subsumes_chk(_,_)), N, [subsumes_chk]).
law(current_predicate(N, clauses_m:subsumes_chk(_,_)), N, [subsumes_chk]).
law(current_predicate(foo, subsumes_chk(_,_)), x, []).
law(current_predicate(_, M:e(_)), M, [clauses_m]).

% Copied clauses belong to the module of the copy.
:- dynamic of/1.
of(X) :- of(X), !, copies_n:of(X), ( X > 1 -> a ; \+ b ), findall(Y, of(Y), _).
of(1).
:- dynamic(copies_m:of/1).
copies_m:(of(X) :- a, of(X)).
copied(From, To, Clauses) :-
    copy_predicate_clauses(From, To),
    strip_module(To, M, Name/Arity), functor(Head, Name, Arity),
    findall(Head-Body, clause(M:Head, Body), Clauses), abolish(To).
law(copied(of/1, as/1, L), L, [[as(Ax)-(of(Ax), !, copies_n:of(Ax), (Ax>1->a;\+b), findall(Bx, of(Bx), _)), as(1)-true]]).
law(copied(of/1, copies_o:as/1, L), L, [[as(Ax)-(of(Ax), !, copies_n:of(Ax), (Ax>1->a;\+b), findall(Bx, of(Bx), _)), as(1)-true]]).
law(copied(copies_m:of/1, as/1, L), L, [[as(Ax)-(a, of(Ax))]]).
law(copied(copies_m:of/1, copies_m:as/1, L), L, [[as(Ax)-(a, of(Ax))]]).
law(copy_predicate_clauses(nosuch/1, as/1), x, [x]).
law(copy_predicate_clauses(_, as/1), x, raises(instantiation_error)).
law((copy_predicate_clauses(append/3, joined/3), joined([a], [b], L)), L, [[a, b]]).
law(copy_predicate_clauses(atom_length/2, xs/2), x, raises(permission_error(access, private_procedure, atom_length/2))).
law(copy_predicate_clauses(of/1, z/0), x, raises(permission_error(modify, static_procedure, z/0))).
law(copy_predicate_clauses(1/1, xs/1), x, raises(type_error(atom, 1))).
law(copy_predicate_clauses(of/x, xs/1), x, raises(type_error(integer, x))).
law(copy_predicate_clauses(of/(-1), xs/1), x, raises(domain_error(not_less_than_zero, -1))).

% A dynamic predicate becomes static and keeps its answers, its cuts and its marks. An
% imported one changes where it is defined; one that is only seen through user is not
% there, nor is one that has nothing but its name.
:- dynamic still/1, marked/1, empty/0, later/1, shared_one/1.
:- multifile marked/1.
still(X) :- X > 1, !, X < 3.
still(1).
marked(1).
shared_one(1).
:- dynamic(compiled_m:there/1).
compiled_m:there(1).
:- compiled_m:export(compiled_m:there/1), import(compiled_m:there/1).
marks(Head, Marks) :- findall(M, ( member(M, [(dynamic), static, (multifile)]), predicate_property(Head, M) ), Marks).
law(( compile_predicates([still/1]), marks(still(_), Ms), findall(X, ( member(X, [1, 2, 3]), still(X) ), Xs) ), Ms-Xs, [[static]-[1, 2]]).
law(( compile_predicates([marked/1]), marks(marked(_), Ms) ), Ms, [[static, (multifile)]]).
law(( compile_predicates([there/1]), marks(compiled_m:there(_), Ms), findall(X, there(X), Xs) ), Ms-Xs, [[static]-[1]]).
law(( compile_predicates([empty/0]), empty ), x, raises(existence_error(procedure, empty/0))).
law(( assertz(later(1)), compile_predicates([later/1]), assertz(later(2)) ), x, raises(permission_error(modify, static_procedure, later/1))).
% Its clauses stay what they are, and a search that is running through them goes on. Others
% come and go meanwhile, often enough that their store is built anew.
:- dynamic moved/1, running/1, churned/1.
moved(1).
moved(X) :- X = 2.
moved(3).
running(1).
running(2).
running(3).
places(H, L) :-
    findall(R-F-N, ( clause(H, _, R), clause_property(R, file(F)), clause_property(R, line_count(N)) ), L).
churn :- forall(between(1, 3000, N), ( assertz(churned(N)), retract(churned(N)) )).
law(( places(moved(_), L1), compile_predicates([moved/1]), churn, places(moved(_), L2), length(L1, N),
      ( L1 == L2 -> Same = yes ; Same = no ), findall(X, moved(X), Xs) ), N-Same-Xs, [3-yes-[1, 2, 3]]).
law(( findall(X, ( running(X), ( X =:= 1 -> compile_predicates([running/1]) ; true ), churn ), Xs), churn,
      findall(X, running(X), Ys) ), Xs-Ys, [[1, 2, 3]-[1, 2, 3]]).
law(( assertz((kept(X) :- atom(X), X \== b)), clause(kept(_), _, R), compile_predicates([kept/1]), churn, clause(H, B, R),
      catch(erase(R), error(permission_error(A, T, R2), _), true), R2 == R ), (H :- B)-A-T,
    [(kept(Y) :- atom(Y), Y \== b)-clause-erase]).
law(( assertz(removed(1)), compile_predicates([removed/1]), abolish(removed/1), churn, assertz(removed(2)), churn,
      findall(X, removed(X), Xs) ), Xs, [[2]]).
law(( compile_predicates([own_static/1]), own_static(X) ), X, [1]).
own_static(1).
law(compile_predicates([compiled_m:shared_one/1]), x, raises(existence_error(procedure, user:compiled_m:shared_one/1))).
law(compile_predicates([unknown_one/1]), x, raises(existence_error(procedure, user:unknown_one/1))).
law(compile_predicates([atom_length/2]), x, raises(existence_error(procedure, user:atom_length/2))).
law(compile_predicates([]), x, [x]).
law(( member(L, [_, [_], [own_static/1|_], [own_static/_], [_/1]]), catch(compile_predicates(L), error(E, _), true) ), E,
    [instantiation_error, instantiation_error, instantiation_error, instantiation_error, instantiation_error]).
law(( member(L, [own_static/1, [unknown_two], [a/b], [1/2], [a/(-1)]]), catch(compile_predicates(L), error(E, _), true) ), E,
    [type_error(list, own_static/1), existence_error(procedure, user:unknown_two), type_error(integer, b), type_error(atom, 1),
     domain_error(not_less_than_zero, -1)]).

% Neither coordinate alone selects the cell. The calls before an edit
% and the calls after it must respect their own occurrence orders.
:- dynamic grid/3.
grid_values(L) :- findall(V, grid(7,8,V), L).
grid_ready :-
    retractall(grid(_,_,_)),
    forall((between(1,9,X),between(1,9,Y)), assertz(grid(X,Y,X-Y))),
    forall(between(1,80,_), once(grid(7,8,_))),
    asserta(grid(7,_,left)), asserta(grid(_,8,right)),
    asserta(grid(7,8,first)), assertz(grid(7,8,7-8)), assertz(grid(_,_,last)).
law((grid_ready,grid_values(L)), L, [[first,right,left,7-8,7-8,last]]).
law(( grid_ready, findall(V, (grid(7,8,V),
      ( V == first -> retractall(grid(_,_,left)), assertz(grid(7,8,new)), garbage_collect
      ; true )), Before), grid_values(After) ), Before-After,
    [[first,right,left,7-8,7-8,last]-[first,right,7-8,7-8,last,new]]).
law(( grid_ready, snapshot((retractall(grid(_,_,right)), asserta(grid(7,8,top)),
      grid_values(Inside))), grid_values(After) ), Inside-After,
    [[top,first,left,7-8,7-8,last]-[first,right,left,7-8,7-8,last]]).
law(( grid_ready, transaction((retract(grid(7,8,first)), assertz(grid(7,8,new)))),
      churn, grid_values(L) ), L, [[right,left,7-8,7-8,last,new]]).
law(( grid_ready, findall(X, grid(X,8,3-8), A), findall(Y, grid(7,Y,7-2), B) ),
    A-B, [[3]-[2]]).

% Repeated identical rows keep separate identities. The open call sees its
% original rows while a fresh call sees the changes, even across collection.
:- dynamic supply/3.
offers(Vs) :- findall(V, supply(_,here,V), Vs).
load_supply :-
    retractall(supply(_,_,_)),
    assertz(supply(_, here, start)),
    forall(between(1,12,I), assertz(supply(slot(I), elsewhere, I))),
    assertz(supply(key(a), here, repeat)), assertz(supply(key(a), here, repeat)),
    assertz(supply(last, _, tail)).

law(( load_supply,
      findall(V-W, ( supply(_,here,V),
              ( V == start ->
                  forall(between(1,60,I), assertz(supply(slot(I), elsewhere, I))),
                  asserta(supply(new, here, first)), once(retract(supply(key(a),here,repeat))),
                  garbage_collect_clauses, offers(W)
              ; W = later ) ), Both),
      offers(Now) ), Both-Now,
    [[start-[first,start,repeat,tail], repeat-later, repeat-later, tail-later]-
       [first,start,repeat,tail]]).
law(( load_supply, once(supply(slot(4),_,_)),
      \+ transaction((retractall(supply(_,_,_)), assertz(supply(_,_,other)),
                       offers([other]), fail)),
      offers(After), findall(K, supply(slot(K),elsewhere,4), Keys) ),
    After-Keys, [[start,repeat,repeat,tail]-[4]]).
law(( load_supply, offers(_), retractall(supply(_,elsewhere,_)), garbage_collect_clauses,
      asserta(supply(slot(0),here,front)), offers(After) ), After,
    [[front,start,repeat,repeat]]).

% A number can be too large for any clause, but it has to be one.
:- dynamic counted/1.
counted(1). counted(2).
law(nth_clause(counted(_), 1000000000000000000000, _), x, []).
law(nth_clause(counted(_), 0, _), x, []).
law(( nth_clause(counted(_), 2, R), clause(counted(X), true, R) ), X, [2]).

:- initialization(( check_laws(clauses), halt )).
