% Predicates that autoload/2 promises: no file is loaded to ask about one, a
% program can still define it itself, and what needs its clauses loads them.
:- use_module(laws).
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

:- initialization(( check_laws(promised), halt )).
