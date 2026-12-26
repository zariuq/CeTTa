:- use_module(laws).
:- use_module(library(record)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Records: compound terms whose arguments have names, types and defaults. */
:- record point(x:integer=0, y:integer=0).
:- record mixed(a, b=1, c:atom, d:list(integer)=[], e:any=f(_), g:oneof([p, q])=p).
:- record line(from:point, to:point=point(1, 1), w:(integer;atom)=1), none.

/* What a declaration makes. */
law(( member(R, [point, none]), findall(P, current_record_predicate(R, P), Ps) ), Ps,
    [[is_point/1, default_point/1, make_point/2, make_point/3, point_data/3, set_point_fields/3,
     set_point_fields/4, set_point_field/3, point_x/2, set_x_of_point/2, set_x_of_point/3,
     nb_set_x_of_point/2, point_y/2, set_y_of_point/2, set_y_of_point/3, nb_set_y_of_point/2],
     [is_none/1, default_none/1, make_none/2, make_none/3, none_data/3, set_none_fields/3,
     set_none_fields/4, set_none_field/3]]).
law(( current_record_predicate(R, P), \+ ( P = N/A, functor(H, N, A), predicate_property(H, defined) ),
     R \== none ), P, []).
law(current_record(R, T), R-T,
    [point-point(x:integer=0, y:integer=0), mixed-mixed(a, b=1, c:atom, d:list(integer)=[], e:any=f(_),
     g:oneof([p, q])=p), line-line(from:point, to:point=point(1, 1), w:(integer;atom)=1), none-none]).
law(( member(Q, [mixed_b/2, foo/2, user:line_w/2, m:line_w/2, set_x_of_point/_]),
     findall(R-Q, current_record_predicate(R, Q), Rs) ), Rs,
    [[mixed-mixed_b/2], [], [line-(user:line_w/2)], [],
     [point-set_x_of_point/2, point-set_x_of_point/3]]).
law(record(foo(a)), x, raises(context_error(nodirective, (record foo(a))))).

/* Defaults, and records with some fields given. */
law(( ( default_point(R) ; default_mixed(R) ; default_line(R) ; default_none(R) ) ), R,
    [point(0, 0), mixed(_, 1, _, [], f(_), p), line(_, point(1, 1), 1), none]).
law(( member(Fs, [[], [x(3)], [y(4), x(3)], [x(3), x(4)]]), make_point(Fs, R) ), R,
    [point(0, 0), point(3, 0), point(3, 4), point(4, 0)]).
law(( member(Fs, [[z(1)], [x=1], foo, [foo], [x(1, 2)]]), ( make_point(Fs, R) -> true ; R = no ) ), R,
    [no, no, no, no, no]).
law(( member(Fs, [[x(1), z(1)], [z(1), y(2), foo, k=1, x], [], [1]]), make_point(Fs, R, Rest) ), R-Rest,
    [point(1, 0)-[z(1)], point(0, 2)-[z(1), foo, k=1, x], point(0, 0)-[], point(0, 0)-[1]]).
law(( member(Fs, [[x(a)], [x(_)], [x(1)|_], [_]]),
     catch(( make_point(Fs, _), fail ), error(E, _), true) ), E,
    [type_error(integer, a), instantiation_error, instantiation_error, instantiation_error]).
law(( member(Fs, [[c(z)], [d([1, 2]), a(_)]]), make_mixed(Fs, R) ), R,
    [mixed(_, 1, z, [], f(_), p), mixed(_, 1, _, [1, 2], f(_), p)]).
law(( member(Fs, [[c(1)], [d([a])], [d(a)], [g(r)], [c(_)]]),
     catch(make_mixed(Fs, _), error(E, _), true) ), E,
    [type_error(atom, 1), type_error(integer, a), type_error(list(integer), a),
     type_error(oneof([p, q]), r), instantiation_error]).

/* Reading. */
law(( member(R, [point(1, 2), point(a, _), foo, point(1), _]),
     ( point_x(R, X) -> true ; X = no ) ), R-X,
    [point(1, 2)-1, point(a, _)-a, foo-no, point(1)-no, point(A, _)-A]).
law(point_data(F, point(1, 2), V), F-V, [x-1, y-2]).
law(( member(F, [x, z]), ( point_data(F, point(1, 2), V) -> true ; V = no ) ), F-V, [x-1, z-no]).

/* Is it one? */
law(( member(R, [point(1, 2), point(a, 2), point(_, 2), _, foo, point(1)]),
     ( is_point(R) -> A = yes ; A = no ) ), A, [yes, no, no, no, no, no]).
law(( member(R, [mixed(_, _, a, [], _, p), mixed(_, _, _, [], _, p), mixed(1, 2, a, [b], 3, p)]),
     ( is_mixed(R) -> A = yes ; A = no ) ), A, [yes, no, no]).
law(( member(R, [line(point(1, 2), point(3, 4), 1), line(point(1, a), point(3, 4), 1),
     line(point(1, 2), foo, b), line(point(1, 2), point(3, 4), 1.5)]),
     ( is_line(R) -> A = yes ; A = no ) ), A, [yes, no, no, no]).
law(( member(R, [none, _, a]), ( is_none(R) -> A = yes ; A = no ) ), A, [yes, no, no]).

/* A record with another value. */
law(( member(G-R, [set_x_of_point(5, point(1, 2), R)-R, set_x_of_point(5, _, R)-R,
     set_a_of_mixed(_, mixed(1, 2, a, [], x, p), R)-R, set_point_field(y(7), point(1, 2), R)-R,
     set_point_fields([y(3), x(5)], point(1, 2), R)-R, set_point_fields([], foo, R)-R,
     set_from_of_line(point(1, 2), line(a, b, c), R)-R]), call(G) ), R,
    [point(5, 2), point(5, _), mixed(_, 2, a, [], x, p), point(1, 7), point(5, 3), foo,
     line(point(1, 2), b, c)]).
law(( member(G, [set_x_of_point(5, foo, _), set_x_of_point(5, point(1, 2), point(1, 2)),
     set_point_field(z(5), point(1, 2), _), set_point_fields([z(5)], point(1, 2), _),
     set_point_fields([x(5)], foo, _)]), call(G) ), x, []).
law(( set_point_fields([x(5), z(1), y(3)], point(1, 2), R, Rest) ), R-Rest, [point(5, 3)-[z(1)]]).
law(( member(G, [set_x_of_point(a, point(1, 2), _), set_x_of_point(_, point(1, 2), _),
     set_point_field(x(a), point(1, 2), _), set_point_fields([x(1.5)], point(1, 2), _),
     set_from_of_line(foo, line(_, _, _), _), set_from_of_line(_, line(_, _, _), _),
     set_w_of_line(1.5, line(_, _, _), _)]), catch(G, error(E, _), true) ), E,
    [type_error(integer, a), instantiation_error, type_error(integer, a), type_error(integer, 1.5),
     type_error((record user:point), foo), instantiation_error, type_error((integer;atom), 1.5)]).

/* A record changed in place, until the program goes back or for good. */
law(( R = point(1, 2), S = f(R, R), ( set_x_of_point(7, R), copy_term(S, A), nb_setval(named_fields, A),
     fail ; nb_getval(named_fields, A) ), set_y_of_point(9, R) ), A-S,
    [f(point(7, 2), point(7, 2))-f(point(1, 9), point(1, 9))]).
law(( R = point(1, 2), ( nb_set_x_of_point(7, R), fail ; true ) ), R, [point(7, 2)]).
law(( L = [point(1, 1), point(2, 2)], forall(member(R, L), set_x_of_point(4, R)), copy_term(L, M),
     forall(member(R, M), nb_set_x_of_point(5, R)) ), L-M,
    [[point(5, 1), point(5, 2)]-[point(5, 1), point(5, 2)]]).
law(( member(G, [set_x_of_point(a, point(1, 2)), nb_set_x_of_point(a, point(1, 2)),
     set_x_of_point(5, _), set_x_of_point(5, foo), nb_set_x_of_point(1, _), nb_set_x_of_point(1, foo)]),
     catch(G, error(E, _), true) ), E,
    [type_error(integer, a), type_error(integer, a), instantiation_error, type_error(compound, foo),
     instantiation_error, type_error(compound, foo)]).

/* One answer each. */
law(( member(G, [default_point(_), is_point(point(1, 2)), point_x(point(1, 2), _),
     point_data(y, point(1, 2), _), set_x_of_point(5, point(1, 2), _), set_x_of_point(5, point(1, 2)),
     nb_set_x_of_point(5, point(1, 2)), make_point([y(1), x(2)], _), make_point([x(1), z(2)], _, _),
     set_point_fields([x(1)], point(1, 2), _), set_point_field(x(1), point(1, 2), _),
     set_point_field(y(1), point(1, 2), _)]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x, x, x, x, x, x, x, x]).
law(( numlist(1, 20000, L), foldl([I, R0, R]>>set_x_of_point(I, R0, R), L, point(0, 0), P) ), P,
    [point(20000, 0)]).

/* The predicates belong to the module of the declaration, and go with its text. */
loaded(Module, Text) :-
    format(string(T), ":- module(~q, []).\n:- use_module(library(record)).\n~w", [Module, Text]),
    setup_call_cleanup(open_string(T, S), load_files(Module, [stream(S), silent(true)]), close(S)).
law(( loaded(named_fields_m, ":- record p(x:integer=3).\nq(X) :- default_p(P), p_x(P, X).\n"),
     named_fields_m:q(A), named_fields_m:default_p(P),
     findall(R-T, current_record(R, named_fields_m:T), Rs),
     ( catch(default_p(_), error(E, _), true) -> true ; true ) ), [A, P, Rs, E],
    [[3, p(3), [p-p(x:integer=3)], existence_error(procedure, default_p/1)]]).

:- initialization(( check_laws(named_fields), halt )).
