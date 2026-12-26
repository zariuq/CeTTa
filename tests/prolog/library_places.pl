% Predicates that are looked for in libraries of the program's own, and those
% that a text says it needs.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, said/1, place/1.

:- initialization(( tmp_file(places, D), make_directory(D), assertz(place(D)) )).
path(Name, Path) :- place(D), atomic_list_concat([D, /, Name], Path).
write_file(Name, Text) :- path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)).

:- initialization(( write_file('pa.pl', ":- module(pa, [pa1/1, pa2/2, pa3//1, append/3]).\npa1(1).\npa2(1, 2).\npa3(X) --> [X].\nappend(_, _, mine).\n"),
                    write_file('pb.pl', ":- module(pb, [pb1/1]).\npb1(1).\n") )).
at(Goal, Answer) :- catch(( call(Goal) -> Answer = yes ; Answer = no ), error(E, _), Answer = E).

law(at(pa1(_), A), A, [existence_error(procedure, pa1/1)]).
law((place(D), make_library_index(D, ['pa.pl']), at(pa1(_), A)), A, [existence_error(procedure, pa1/1)]).
law((place(D), autoload_path(D), pa1(X)), X, [1]).
law((place(D), user:file_search_path(autoload, D)), x, [x]).
law((phrase(pa3(X), [1]), predicate_property(pa3(_,_,_), imported_from(M))), X-M, [1-pa]).
law(places_m:pa2(X, Y), X-Y, [1-2]).
% The library of the system comes first.
law(append([a], [b], L), L, [[a, b]]).
law(at(pb1(_), A), A, [existence_error(procedure, pb1/1)]).
law((path('INDEX.pl', I), delete_file(I), place(D), make_library_index(D), at(pb1(_), A), reload_library_index, at(pb1(_), B)), A-B,
    [existence_error(procedure, pb1/1)-yes]).
law((place(D), autoload_path(D), findall(x, user:file_search_path(autoload, D), L)), L, [[x]]).

% A text can say what it needs.
own(1).
:- dynamic needed/2.
needs(What, List) :-
    retractall(said(_)),
    setup_call_cleanup(asserta((user:message_hook(error(E, _), error, _) :- assertz(said(E))), Ref), once(require(List)), erase(Ref)),
    findall(E, retract(said(E)), Said), assertz(needed(What, Said)).
:- needs(list, [sumlist/2, atom_length/2, last/2]).
:- needs(comma, (max_list/2, pairs_keys/2)).
:- needs(nothing, []).
:- needs(unknown, [no_such_p/3, own/1]).
:- needs(elsewhere, places_n:[subtract/3]).
law(needed(What, Said), What-Said,
    [list-[], comma-[], nothing-[], unknown-[existence_error(procedure, no_such_p/3), existence_error(procedure, own/1)],
     elsewhere-[]]).
law((sumlist([1,2], S), last([1,2], L), max_list([1,2], M), pairs_keys([a-b], K)), S-L-M-K, [3-2-2-[a]]).
law(places_n:subtract([a,b], [a], X), X, [[b]]).
law(require(_), x, raises(instantiation_error)).
law(require([_]), x, raises(instantiation_error)).
law(require(foo), x, raises(type_error(predicate_indicator, foo))).
law(require([own/1, foo]), x, raises(type_error(predicate_indicator, foo))).

finish :- forall(member(N, ['pa.pl', 'pb.pl', 'INDEX.pl']), ( path(N, P), delete_file(P) )), place(D), delete_directory(D).

% A program can name a library whose predicates are built in.
from_library(Module, Library, Goal, A) :- Module:use_module(library(Library)), at(Module:Goal, A).
law(from_library(built1, dif, ( dif(X, a), \+ X = a, X = b ), A), A-X, [yes-b]).
law(( built2:use_module(library(dif), [dif/2]), at(built2:( dif(X, a), X = a ), A) ), A, [no]).
law(from_library(built3, streams, with_output_to(string(T), write(a), []), A), A-T, [yes-"a"]).
law(( write_file(few, "ab"), path(few, F), from_library(built4, pio, phrase_from_file([X, Y], F), A),
     delete_file(F) ), A-X-Y, [yes-97-98]).
law(( member(L, [dif, streams]), module_property(L, exports(P)) ), L-P,
    [dif-[dif/2], streams-[with_output_to/3]]).
law(( use_module(library(pure_input)), module_property(pio, exports(P)),
     module_property(pure_input, exports(Q)), msort(P, S), msort(Q, S), length(S, N) ), N, [10]).
law(( retractall(said(_)),
     setup_call_cleanup(asserta((user:message_hook(T, warning, _) :- assertz(said(T))), Ref),
     use_module(library(tabling)), erase(Ref)), findall(T, retract(said(T)), L) ), L,
    [[tabling(deprecated_library)]]).

:- initialization(( check_laws(library_places), finish, halt )).
