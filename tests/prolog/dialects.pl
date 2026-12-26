:- use_module(laws).
:- use_module(library(dialect)).
:- use_module(library(filesex)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Texts that are written for another Prolog. */

/* loaded(+Texts, -Notes): Texts are Name-Lines. The first one is loaded in a directory that has them
 * all. What they note with note/1 is collected. */
:- dynamic noted/1.
note(X) :- assertz(noted(X)).
notes(Notes) :- findall(X, retract(noted(X)), Notes).
note_dialect :- now(Dialect), note(Dialect).
loaded(Texts, Notes) :-
    Texts = [Name-_|_], with_files(Texts, load_files(Name, [silent(true)])), notes(Notes).
:- meta_predicate with_files(+, 0).
with_files(Texts, Goal) :-
    tmp_file(dialects, Place), make_directory(Place), working_directory(Old, Place),
    call_cleanup(( forall(member(Name-Lines, Texts), new_file(Name, Lines)), once(Goal) ),
        ( working_directory(_, Old), delete_directory_and_contents(Place) )).
new_file(Name, Lines) :-
    file_directory_name(Name, Directory), make_directory_path(Directory),
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open(Name, write, Out, [encoding(utf8)]), write(Out, Text), close(Out)).
now(Dialect) :- prolog_load_context(dialect, Dialect).

/* The rest of the file is for the dialect, and the file after it is not. */
law(( now(A), loaded(['a.pl'-[":- user:note_dialect.", ":- expects_dialect(other).",
     ":- user:note_dialect.", ":- current_prolog_flag(emulated_dialect, F), user:note(F).", "a(1).",
     ""]], L), now(B) ), [A, L, B], [[swi, [swi, other, other], swi]]).
law(( loaded(['a.pl'-[":- expects_dialect(one).", ":- expects_dialect(two).", ":- user:note_dialect.",
     ":- expects_dialect(swi).", ":- user:note_dialect.", ""]], L), now(B) ), L-B, [[two, swi]-swi]).
law(( member(Load, [":- include(b).", ":- load_files(b, [silent(true)])."]),
     loaded(['a.pl'-[":- expects_dialect(one).", Load, ":- user:note_dialect.", ""],
     'b.pl'-[":- expects_dialect(two).", ":- user:note_dialect.", ""]], L), now(B) ), L-B,
    [[two, two]-swi, [two, one]-swi]).
law(( expects_dialect(other), now(A), current_prolog_flag(emulated_dialect, F), expects_dialect(swi),
     now(B) ), [A, F, B], [[other, other, swi]]).
law(( member(D, [_, 1, "swi", f(x)]), catch(expects_dialect(D), error(E, _), true) ), E,
    [instantiation_error, type_error(atom, 1), type_error(atom, "swi"), type_error(atom, f(x))]).

/* library(dialect/Name) has what the dialect gives to the module. */
:- multifile user:file_search_path/2.
:- dynamic user:file_search_path/2.
law(( with_files(['a.pl'-[":- module(in_a, [made/1]).", ":- expects_dialect(made_up).",
     "made(X) :- of_made_up(X).", ":- user:note_dialect.", ""],
     'dialect/made_up.pl'-[":- module(made_up, [of_made_up/1]).", ":- user:note_dialect.",
     "of_made_up(yes).", ""]], ( working_directory(D, D), asserta(user:file_search_path(library, D), R),
     load_files('a.pl', [silent(true)]), in_a:made(X), erase(R) )), notes(L),
     ( predicate_property(in_a:of_made_up(_), imported_from(M)) -> true ; M = none ) ), [X, L, M],
    [[yes, [swi, made_up], made_up]]).

/* source_exports(+Source, ?Export) reads the first sentence of the text, and loads nothing. */
law(( with_files(['a.pl'-["#!/usr/bin/env swipl", "% first",
     ":- module(not_loaded, [p/1, op(700, xfx, ===>), q//2, (===>)/2]).", ":- user:note(loaded).", ""]],
     findall(E, source_exports(a, E), L)), notes(Ns),
     ( current_module(not_loaded) -> M = yes ; M = no ) ), [L, Ns, M],
    [[[p/1, op(700, xfx, ===>), q//2, ===> / 2], [], no]]).
law(( with_files(['a.pl'-[":- module(m, [p/1, q//2]).", ""], 'b.pl'-["p(1).", ""],
     'c.pl'-[":- module(m, [p/1", ""], 'd.pl'-[]], findall(S-E, ( member(S-E, [a-p/1, a-q/2, a-q//2,
     'a.pl'-p/1, "a"-p/1, b-p/1, c-p/1, d-_, no_such-_]), source_exports(S, E) ), L)) ), L,
    [[a-p/1, a-q//2, 'a.pl'-p/1, "a"-p/1]]).
law(( member(E, [append/3, no_such/3, foo]),
     ( source_exports(library(lists), E) -> R = yes ; R = no ) ), E-R,
    [append/3-yes, no_such/3-no, foo-no]).
law(( member(S, [library(lists), library(no_such_library), _]),
     catch(( exists_source(S) -> R = yes ; R = no ), error(E, _), R = E) ), R,
    [yes, no, instantiation_error]).
law(( catch(source_exports(_, append/3), error(E, _), true) ), E, [instantiation_error]).
law(( call_cleanup(source_exports(library(lists), append/3), D = yes), D == yes ), x, [x]).

:- initialization(( check_laws(dialects), halt )).
