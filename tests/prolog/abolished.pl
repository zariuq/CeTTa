% Modules that are abolished.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic place/1.
:- multifile known/1.
:- dynamic known/1.
:- initialization(( tmp_file(abolished, D), make_directory(D), assertz(place(D)) )).
path(Name, Path) :- place(D), atomic_list_concat([D, Name], /, Path).
write_file(Name, Text) :- path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)).
% a module made by its clauses
made(M) :- made(M, 1), assertz((M:next(X) :- M:value(Y), X is Y+1)), assertz(M:pair(a, b)).
made(M, V) :- assertz(M:value(V)).
% a module from a file, whose name is also the one of the file
from_file(M) :-
    atom_concat(M, '.pl', File), path(File, Path),
    format(atom(Text), ":- module(~w, [shown/1]).~n:- multifile user:known/1.~nuser:known(~w).~nshown(X) :- own(X).~nown(~w).~n", [M, M, M]),
    write_file(File, Text), use_module(Path).
defined(M, L) :- findall(N/A, ( current_predicate(M:N/A), functor(H, N, A), \+ predicate_property(M:H, imported_from(_)) ), L0), msort(L0, L).
outcome(G, A) :- catch(( G -> A = true ; A = false ), error(E, _), A = E).

% Predicates of every kind are gone, the module stays and can be used again.
law((made(ab1), defined(ab1, L), abolish_module(ab1), defined(ab1, M), outcome(ab1:value(_), A)), [L, M, A], [[[next/1, pair/2, value/1], [], existence_error(procedure, ab1:value/1)]]).
law((made(ab2), abolish_module(ab2), ( current_module(ab2) -> C = yes ; C = no ), made(ab2, 7), findall(X, ab2:value(X), L), outcome(ab2:next(_), A)), [C, L, A], [[yes, [7], existence_error(procedure, ab2:next/1)]]).
law((abolish_module(ab_never), ( current_module(ab_never) -> C = yes ; C = no )), C, [no]).
law((made(ab3), abolish_module(ab3), abolish_module(ab3), defined(ab3, L)), L, [[]]).
law((dynamic(ab4:changing/1), assertz(ab4:changing(1)), multifile(ab4:shared/1), abolish_module(ab4), outcome(ab4:changing(_), A), outcome(ab4:shared(_), B)), A-B, [existence_error(procedure, ab4:changing/1)-existence_error(procedure, ab4:shared/1)]).
law((thread_local(ab5:local/1), assertz(ab5:local(1)), made(ab5), abolish_module(ab5), defined(ab5, L), findall(X, ab5:local(X), M)), L-M, [[local/1]-[1]]).

% Its exports, its class, its import modules.
law((made(ab6), ab6:export(ab6:value/1), module_property(ab6, exports(L)), abolish_module(ab6), module_property(ab6, exports(M))), L-M, [[value/1]-[]]).
law((made(ab7), set_module(ab7:class(library)), abolish_module(ab7), module_property(ab7, class(C))), C, [user]).
law((made(ab8), made(ab9, 5), assertz(ab9:only(x)), add_import_module(ab8, ab9, start), findall(X, ab8:only(X), L), abolish_module(ab8), findall(I, import_module(ab8, I), M), outcome(ab8:only(_), A)), [L, M, A], [[[x], [user], existence_error(procedure, ab8:only/1)]]).
law((made(ab10), abolish_module(ab10), findall(X, ab10:known(X), L), outcome(ab10:append([a], [b], _), A)), L-A, [[]-true]).

% What another module has imported from it is undefined, until it exists again.
law((made(ab11), ab11:export(ab11:value/1), ab12:import(ab11:value/1), findall(X, ab12:value(X), L), abolish_module(ab11), outcome(ab12:value(_), A), made(ab11, 3), findall(X, ab12:value(X), M)), [L, A, M], [[[1], existence_error(procedure, ab11:value/1), [3]]]).

% A call that runs keeps its clauses.
law((made(ab13), made(ab13, 2), made(ab13, 3), findall(X, ( ab13:value(X), ( X =:= 1 -> abolish_module(ab13) ; true ) ), L)), L, [[1, 2, 3]]).
law((made(ab14), assertz((ab14:go(X) :- abolish_module(ab14), X = went)), ab14:go(X), outcome(ab14:go(_), A)), X-A, [went-existence_error(procedure, ab14:go/1)]).
law((made(ab15), clause(ab15:value(_), true, R), abolish_module(ab15), ( clause(_, _, R) -> A = yes ; A = no )), A, [no]).

% The file of the module is unloaded.
law((from_file(ab16), findall(X, known(X), L), findall(X, shown(X), M), abolish_module(ab16), findall(X, known(X), N), outcome(ab16:own(_), A), path('ab16.pl', P), ( source_file(P) -> B = yes ; B = no )), [L, M, N, A, B], [[[ab16], [ab16], [], existence_error(procedure, ab16:own/1), no]]).
law((from_file(ab17), abolish_module(ab17), path('ab17.pl', P), use_module(P), findall(X, ab17:shown(X), L), findall(X, known(X), M)), L-M, [[ab17]-[ab17]]).

% A library is loaded anew when it is needed.
law((append([a], [b], L), abolish_module(lists), append([a], [b], M)), L-M, [[a, b]-[a, b]]).

% What is refused.
law(abolish_module(user), x, raises(permission_error(abolish, module, user))).
law(abolish_module(system), x, raises(permission_error(abolish, module, system))).
law((made(ab18), set_module(ab18:class(system)), outcome(abolish_module(ab18), A), findall(X, ab18:value(X), L), set_module(ab18:class(user)), abolish_module(ab18), defined(ab18, M)), [A, L, M], [[permission_error(abolish, module, ab18), [1], []]]).
law(abolish_module(_), x, raises(instantiation_error)).
law(abolish_module(1), x, raises(type_error(atom, 1))).
law(abolish_module("ab1"), x, raises(type_error(atom, "ab1"))).
law(abolish_module(f(x)), x, raises(type_error(atom, f(x)))).
law(abolish_module(ab1:ab2), x, raises(type_error(atom, ab1:ab2))).


:- initialization(( check_laws(abolished), halt )).
