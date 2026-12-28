:- use_module(laws).
:- use_module(library(modules)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Modules that exist while a goal runs. */

p(here).
:- meta_predicate raised(0, -).
raised(Goal, Result) :-
    (   catch(Goal, error(Formal, _), true) -> ( nonvar(Formal) -> Result = Formal ; Result = yes )
    ;   Result = no
    ).
:- meta_predicate what(0, ?, -).
what(Goal, Template, Results) :- findall(Template, Goal, Results).
/* Setup and goal are found where they are written, and run in the module. */
law(( in_temporary_module(M, assertz(q(1)), ( call(q(X)), p(Y), context_module(C) )),
     ( C == M -> R = same ; R = other ), sub_atom(M, 0, 4, _, S) ), X-Y-R-S, [1-here-same-'tmp-']).
law(raised(in_temporary_module(_, assertz(q(1)), q(_)), R), R, [existence_error(procedure, q/1)]).
law(what(in_temporary_module(m1, ( assertz(q(1)), assertz(m1:q(2)) ), call(q(X))), X, L), L, [[1, 2]]).
law(( in_temporary_module(m2, ( member(X, [1, 2]) ; true ), member(Y, [a, b])), Y == b ), X-Y, [1-b]).
law(( member(G, [in_temporary_module(_, fail, true), in_temporary_module(_, true, fail),
     in_temporary_module(_, throw(error(a, b)), true),
     in_temporary_module(_, true, throw(error(c, d)))]), raised(G, R) ), R, [no, no, a, c]).

/* What it held is gone. The module itself stays, empty. */
law(( in_temporary_module(m3, ( assertz(m3:q(1)), dynamic(m3:d/1), op(700, xfx, m3:(===>)) ), true),
     findall(N/A, current_predicate(m3:N/A), L), findall(P, current_op(P, _, m3:(===>)), O),
     ( predicate_property(m3:d(_), dynamic) -> D = yes ; D = no ),
     module_property(m3, class(C)) ), [L, O, D, C], [[[], [], no, temporary]]).
law(( in_temporary_module(m4, use_module(library(lists)), call(sum_list([1, 2], X))),
     ( predicate_property(m4:sum_list(_, _), imported_from(_)) -> I = yes ; I = no ),
     sum_list([3, 4], Y) ), X-I-Y, [3-yes-7]).
law(( catch(in_temporary_module(m5, assertz(m5:q(1)), throw(oops)), B, true),
     findall(N/A, current_predicate(m5:N/A), L) ), B-L, [oops-[]]).
law(( in_temporary_module(m6, assertz(m6:q(1)), clause(m6:q(_), true, R)),
     ( catch(clause(_, _, R), _, fail) -> S = there ; S = gone ) ), S, [gone]).
law(( in_temporary_module(m7, assertz(m7:q(1)), true),
     in_temporary_module(m7, assertz(m7:q(2)), what(m7:q(X), X, L)) ), L, [[2]]).
law(( call_cleanup(in_temporary_module(_, true, true), D = yes),
     call_cleanup(in_temporary_module(_, true, member(X, [1, 2])), E = yes) ), D-E-X,
    [yes-_-1, yes-yes-2]).

/* A program from a stream, isolated. */
law(( in_temporary_module(m8, open_string("a(1). a(2). b(Y) :- a(X), Y is X*10.", S),
     ( load_files(m8:text, [stream(S)]), findall(X, m8:b(X), L) )), raised(m8:b(_), R) ), L-R,
    [[10, 20]-existence_error(procedure, m8:b/1)]).

/* The present one. */
law(( in_temporary_module(m9, true, ( current_temporary_module(A),
     in_temporary_module(m10, true, current_temporary_module(B)) )) ), A-B, [m9-m10]).
law(( \+ \+ in_temporary_module(m11, true, true),
     ( current_temporary_module(M) -> true ; M = none ) ), M, [none]).

/* Names that can't be used. */
law(( assertz(m12:q(1)), member(M, [m12, user, lists, f(x), 1, "abc"]),
     raised(in_temporary_module(M, true, true), R) ), R,
    [permission_error(module_property, class, temporary),
     permission_error(module_property, class, temporary),
     permission_error(module_property, class, temporary),
     type_error(module_property, f(x):class(temporary)),
     type_error(module_property, 1:class(temporary)),
     type_error(module_property, "abc":class(temporary))]).
law(( member(G, [in_temporary_module(_, _, true), in_temporary_module(_, true, _)]), raised(G, R) ), R,
    [instantiation_error, instantiation_error]).

:- initialization(( check_laws(temporary_modules), halt )).
