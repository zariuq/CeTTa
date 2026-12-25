% Themes: what happens when the flag theme gets a new value.
:- use_module(laws).
:- use_module(library(ansi_term)).
:- use_module(library(filesex)).
:- discontiguous law/3.
:- dynamic([told/1, here/1]).
:- multifile prolog:theme/1, prolog:theme_hook/1, prolog:theme_base/2, prolog:console_color/3, user:file_search_path/2.
:- set_prolog_flag(color_term, true).

% A library with two themes. One of them varies the other.
file('sea.pl', [(:- module(theme_sea, [])), (:- multifile([prolog:theme/1, prolog:console_color/3])), prolog:theme(sea), prolog:console_color(sea, wave, fg(blue)),
                prolog:console_color(sea, sand, fg(yellow)), (:- initialization(assertz(user:told(loaded(sea)))))]).
file('pond.pl', [(:- module(theme_pond, [])), (:- multifile([prolog:theme/1, prolog:theme_base/2, prolog:console_color/3])), prolog:theme(pond), prolog:theme_base(pond, sea),
                 prolog:console_color(pond, wave, fg(green)), (:- initialization(assertz(user:told(loaded(pond)))))]).
:- tmp_file(themes, Dir), assertz(here(Dir)), directory_file_path(Dir, theme, Themes), make_directory_path(Themes),
   forall(file(Name, Clauses),
          ( directory_file_path(Themes, Name, File),
            setup_call_cleanup(open(File, write, Out), forall(member(C, Clauses), format(Out, '~q .~n', [C])), close(Out)) )).
user:file_search_path(library, Dir) :- here(Dir).

prolog:theme_hook(Theme) :- current_prolog_flag(theme, Old), findall(T, prolog:theme(T), Known), assertz(told(Theme-Old-Known)).
prolog:theme_hook(refused) :- throw(refused).
changed(Theme, New-Told) :-
    retractall(told(_)), catch(set_prolog_flag(theme, Theme), refused, assertz(told(no))),
    current_prolog_flag(theme, New), findall(T, told(T), Told).

% Each law starts where the one before it ends.
law(( ansi_sgr(comment, _), changed(default, S) ), S, [default-[]]).
law(changed(sea, S), S, [sea-[loaded(sea), sea-default-[sea]]]).
law((member(C, [wave, sand]), ansi_sgr(C, S)), S, ["\e[34m", "\e[33m"]).
law(changed(sea, S), S, [sea-[]]).
law(changed(refused, S), S, [sea-[refused-sea-[sea], no]]).
law(changed(pond, S), S, [pond-[loaded(pond), pond-sea-[sea, pond]]]).
law((member(C, [wave, sand]), ansi_sgr(C, S)), S, ["\e[32m", "\e[33m"]).
law(changed(sea, S), S, [sea-[sea-pond-[sea, pond]]]).
law((member(T, ['no such theme', 'a/b', '']), changed(T, S)), S,
    ['no such theme'-['no such theme'-sea-[sea, pond]], 'a/b'-['a/b'-'no such theme'-[sea, pond]], ''-[''-'a/b'-[sea, pond]]]).
law(changed(default, S), S, [default-[default-''-[sea, pond]]]).
law((member(C, [wave, sand]), ansi_sgr(C, S)), S, ["\e[34m", "\e[33m"]).
law(set_prolog_flag(theme, _), x, raises(instantiation_error)).
law(changed(1, _), x, raises(type_error(atom, 1))).
law(findall(T, told(T), L), L, [[]]).
law(( create_prolog_flag(theme, pond, []), current_prolog_flag(theme, New), findall(T, told(T), L) ), New-L, [pond-[pond-default-[sea, pond]]]).
law(( here(Dir), delete_directory_and_contents(Dir), \+ exists_directory(Dir) ), x, [x]).

:- initialization(( check_laws(themes), halt )).
