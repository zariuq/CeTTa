% Predicates that autoload/2 promises: no file is loaded to ask about one, a
% program can still define it itself, and what needs its clauses loads them.
:- use_module(laws).
:- use_module(library(filesex)).
:- use_module(library(predicate_options)).
:- autoload(library(heaps), [heap_size/2]).
:- autoload(library(gensym), [reset_gensym/1]).
:- autoload(library(ugraphs), [vertices/2]).
:- autoload(library(pairs), [pairs_values/2]).
:- autoload(library(nb_set), [empty_nb_set/1]).
:- autoload(library(date), [parse_time/2]).
:- discontiguous law/3.

here(Module, M) :- ( current_module(Module) -> M = there ; M = away ).

% Wrapping is refused, as for an imported predicate.
law(( catch(wrap_predicate(heap_size(_, _), w, W, W), error(E, _), true), here(heaps, M) ), E-M,
    [permission_error(redefine, imported_procedure, heap_size/2)-away]).
law(unwrap_predicate(heap_size/2, w), x, []).

% Its options are looked for among the declarations; to check it, it is loaded.
law(( findall(A, current_option_arg(heap_size/2, A), As), here(heaps, M) ), As-M, [[]-away]).
law(( findall(A, current_predicate_option(heap_size/2, A, _), As), here(heaps, M) ), As-M, [[]-away]).
law(( check_predicate_options(heap_size/2), here(heaps, M) ), M, [there]).

% The first clause of the program takes the place of the promise, and those who
% listen to the predicate hear of it.
:- dynamic heard/1.
hear(Event, _) :- assertz(heard(Event)).
law(( prolog_listen(reset_gensym/1, hear), here(gensym, M0), assertz(reset_gensym(a)), here(gensym, M),
      findall(X, reset_gensym(X), Xs), findall(H, heard(H), Hs) ), M0-M-Xs-Hs, [away-away-[a]-[assertz]]).
own(1, 2).
own(X, Y) :- Y = f(X), !.
law(( copy_predicate_clauses(own/2, vertices/2), here(ugraphs, M), findall(Y, vertices(1, Y), Ys) ), M-Ys,
    [away-[2, f(1)]]).

% To copy or to see its clauses it is loaded.
law(( copy_predicate_clauses(pairs_values/2, seconds/2), here(pairs, M), seconds([a-1, b-2], L) ), M-L, [there-[1, 2]]).
law(( once(clause(empty_nb_set(_), _)), here(nb_set, M) ), M, [there]).

% It is no dynamic predicate, and one that only a library has is unknown.
law(( compile_predicates([parse_time/2]), here(date, M) ), M, [away]).
law(compile_predicates([list_to_heap/2]), x, raises(existence_error(procedure, user:list_to_heap/2))).

% Texts of a directory of their own. In the lines, # is the number of the law:
% lib# has a#(lib) and b#(lib), and the module ex# exports a#/1.
:- dynamic place/1.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
:- tmp_file(promised, D), make_directory(D), assertz(place(D)).
user:message_hook(_, _, _).                       % nothing is shown
numbered(N, Line, Numbered) :-
    atomic_list_concat(Parts, #, Line), atomic_list_concat(Parts, N, Numbered).
file(N, Name0, Lines) :-
    place(D), numbered(N, Name0, Name), directory_file_path(D, Name, Path),
    setup_call_cleanup(open(Path, write, S),
                       forall(( member(L, Lines), numbered(N, L, T) ), format(S, "~w~n", [T])), close(S)).
given(N, Lines) :-
    file(N, 'lib#.pl', [":- module(lib#, [a#/1, b#/1]).", "a#(lib).", "b#(lib)."]),
    file(N, 'ex#.pl', [":- module(ex#, [a#/1, t#/1]).", "t#(X) :- a#(X)."|Lines]).
load(Name) :- load(Name, []).
load(Name, Options) :- place(D), directory_file_path(D, Name, Path), load_files(Path, Options).
outcome(G, O) :- catch(( G -> O = yes ; O = no ), error(E, _), O = E).
value(M:Name, V) :- catch(( call(M:Name, X) -> V = X ; V = no ), error(E, _), V = E).
% Those of the modules that have the name of their own, or have imported it.
having(Ms, Name, L) :- findall(M, ( member(M, Ms), current_predicate(M:N/1), N == Name ), L).

% A module exports what it only has by a promise. The call loads the library
% into the module that made the promise, whoever has imported the name.
law(( given(1, [":- autoload(lib#, [a#/1])."]), load(ex1), here(lib1, H), value(user:a1, X),
      having([user, ex1, lib1], a1, L) ), H-X-L, [away-lib-[user, ex1, lib1]]).
law(( given(2, [":- autoload(lib#)."]), load(ex2), here(lib2, H), value(user:a2, X),
      having([user, ex2, lib2], a2, L) ), H-X-L, [away-lib-[user, ex2, lib2]]).
law(( given(3, [":- autoload(lib#, [a#/1])."]), file(3, 'via#.pl', [":- module(via#, []).", ":- reexport(ex#)."]),
      load(via3), here(lib3, H), value(user:a3, X), having([user, via3, ex3], a3, L) ), H-X-L,
    [away-lib-[user, via3, ex3]]).
law(( given(4, [":- autoload(lib#, [a#/1])."]), load(ex4, [imports([a4/1 as z4])]), value(user:z4, X),
      having([user, ex4], a4, L) ), X-L, [lib-[ex4]]).
law(( given(5, [":- autoload(lib#, [a#/1])."]), load(ex5), clause(a5(X), true), here(lib5, H) ), X-H, [lib-there]).

% A module that inherits the name leaves the library to the one that named the
% predicate. A declaration without names serves whoever calls.
law(( given(6, [":- autoload(lib#, [a#/1])."]), load(ex6, [imports([])]), set_module(in6:base(ex6)), value(in6:a6, X),
      having([in6, ex6], a6, L) ), X-L, [lib-[ex6]]).
law(( given(7, [":- autoload(lib#)."]), load(ex7, [imports([])]), set_module(in7:base(ex7)), value(in7:a7, X),
      having([in7, ex7], a7, L) ), X-L, [lib-[in7]]).

% The predicate is the library's as if it were imported: a text cannot declare
% it or give it clauses. What it had before the promise stays.
law(( given(8, [":- autoload(lib#, [a#/1]).", "a#(own).", ":- dynamic a#/1."]), load(ex8), value(ex8:a8, X) ), X, [lib]).
law(( given(9, [":- autoload(lib#, [a#/1])."]), load(ex9, [imports([])]),
      member(D, [dynamic(a9/1), multifile(a9/1), discontiguous(a9/1), public(a9/1), table(a9/1), meta_predicate(a9(?))]),
      outcome(ex9:D, O), here(lib9, H) ), D-O-H,
    [dynamic(a9/1)-permission_error(redefine, imported_procedure, ex9:a9/1)-away,
     multifile(a9/1)-permission_error(redefine, imported_procedure, ex9:a9/1)-away,
     discontiguous(a9/1)-permission_error(redefine, imported_procedure, ex9:a9/1)-away,
     public(a9/1)-permission_error(redefine, imported_procedure, ex9:a9/1)-away,
     table(a9/1)-permission_error(redefine, imported_procedure, ex9:a9/1)-away,
     meta_predicate(a9(?))-permission_error(redefine, imported_procedure, ex9:a9/1)-away]).
law(( given(10, ["a#(own).", ":- autoload(lib#, [a#/1])."]), load(ex10), value(ex10:a10, X), here(lib10, H) ), X-H,
    [own-away]).
law(( given(11, [":- autoload(lib#).", "a#(own)."]), load(ex11), value(ex11:a11, X), here(lib11, H) ), X-H, [own-away]).
law(( given(12, [":- autoload(lib#, [a#/1])."]), load(ex12, [imports([])]), ex12:assertz(a12(own)), value(ex12:t12, X),
      here(lib12, H) ), X-H, [own-away]).

% What can be asked without the library, and what cannot.
law(( given(13, [":- autoload(lib#, [a#/1])."]), load(ex13, [imports([])]),
      member(G, [current_predicate(ex13:a13/1), predicate_property(ex13:a13(_), undefined),
                 predicate_property(ex13:a13(_), implementation_module(ex13)), predicate_property(ex13:a13(_), exported),
                 predicate_property(ex13:a13(_), imported_from(lib13))]),
      outcome(G, O), here(lib13, H) ), O-H, [yes-away, yes-away, yes-away, yes-there, yes-there]).

% A text that is loaded again gives other promises, or none.
law(( given(14, [":- autoload(lib#, [a#/1])."]), load(ex14, [imports([])]),
      given(14, [":- autoload(lib#, [b#/1]).", "u#(X) :- b#(X)."]), load(ex14, [imports([])]), here(lib14, H),
      value(ex14:u14, X) ), H-X, [away-lib]).
law(( given(15, [":- autoload(lib#)."]), load(ex15, [imports([])]), given(15, []), load(ex15, [imports([])]),
      value(ex15:t15, X), here(lib15, H) ), X-H, [existence_error(procedure, ex15:a15/1)-away]).
law(( given(16, [":- autoload(lib#, [a#/1])."]), load(ex16, [imports([])]), place(D),
      directory_file_path(D, 'ex16.pl', F), unload_file(F), value(ex16:a16, X), here(lib16, H) ), X-H,
    [existence_error(procedure, ex16:a16/1)-away]).
law(( given(17, [":- autoload(lib#, [a#/1])."]), member(_, [1, 2]), load(ex17, [imports([])]), value(ex17:t17, X) ),
    X, [lib, lib]).

:- initialization(( check_laws(promised), place(D), delete_directory_and_contents(D), halt )).
