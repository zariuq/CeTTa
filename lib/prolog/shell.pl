/* Commands on files and directories that a user types at the prompt. */
:- module(shell, [
    shell/0, shell_command/1, ls/0, ls/1, cd/0, cd/1, pushd/0, pushd/1, popd/0, dirs/0, pwd/0, mv/2,
    rm/1, cls/0]).
:- autoload(library(lists), [nth1/3]).
:- autoload(library(error), [must_be/2, existence_error/2]).
:- autoload(library(filesex), [directory_file_path/3]).
:- autoload(library(prolog_source), [path_segments_atom/2]).

/* file_style(+File, -Style): how ls/1 shows a file: Style is url for a link, or a style of
 * ansi_format/3. The first answer counts. Files of Prolog are links. */
:- multifile file_style/2.
:- dynamic file_style/2.
file_style(File, url) :-
    file_name_extension(_, Extension, File), user:prolog_file_type(Extension, source), !.

:- multifile prolog:message//1.

/* ----- The shell itself ----- */

/* An interactive shell runs until its user leaves it. Its status is of no interest here. */
shell :- shell_command(Shell), shell(Shell, _).

/* shell_command(-Shell): the flag shell, what the user of the system has chosen, or the usual one. */
shell_command(Shell) :-
    ( chosen_shell(Shell0), access_file(Shell0, execute) -> true ; existence_error(config, shell) ),
    Shell = Shell0.
chosen_shell(Shell) :- current_prolog_flag(shell, Shell).
chosen_shell(Shell) :- getenv('SHELL', Shell).
chosen_shell(Shell) :- current_prolog_flag(posix_shell, Shell).

/* ----- Directories ----- */

cd :- cd(~).
cd(Spec) :- one_name(Spec, Directory), working_directory(_, Directory).

/* The directories that pushd left, the last one first. pushd(N) goes to the Nth of them. */
:- dynamic left/1.

pushd :-
    (   retract(left(Directory)) -> pushd_to(Directory)
    ;   warn('Directory stack empty', [])
    ).
pushd(N) :- integer(N), !,
    findall(Directory, left(Directory), Left),
    (   nth1(N, Left, Directory)
    ->  once(retract(left(Directory))), pushd_to(Directory),
        print_message(information, shell(directory(Directory)))
    ;   warn('Directory stack not that deep', [])
    ).
pushd(Spec) :- one_name(Spec, Directory), pushd_to(Directory).
pushd_to(Directory) :- working_directory(Old, Directory), asserta(left(Old)).

popd :-
    (   retract(left(Directory))
    ->  working_directory(_, Directory), print_message(information, shell(directory(Directory)))
    ;   warn('Directory stack empty', [])
    ).

dirs :-
    working_directory(Current, Current), findall(Directory, left(Directory), Left),
    labelled([Current|Left], Entries), print_message(information, shell(file_set(Entries))).
labelled([], []).
labelled([Directory|Directories], [dir(Directory, Name)|Entries]) :-
    plain(Directory, Name), labelled(Directories, Entries).

pwd :- working_directory(Current, Current), print_message(information, format('~w', [Current])).

/* plain(+Directory, -Name): without the slash at the end. */
plain(Directory, Name) :-
    ( Directory \== (/), atom_concat(Name0, /, Directory) -> Name = Name0 ; Name = Directory ).

/* ----- Files ----- */

ls :- ls('.').
ls(Spec) :-
    names(Spec, Names),
    (   Names = [Directory], exists_directory(Directory)
    ->  directory_files(Directory, All), visible(All, Files0), msort(Files0, Files),
        entries(Files, Directory, Entries)
    ;   entries(Names, '', Entries)
    ),
    print_message(information, shell(file_set(Entries))).

visible([], []).
visible([File|Files], Visible) :-
    ( sub_atom(File, 0, _, _, '.') -> Visible = Visible1 ; Visible = [File|Visible1] ),
    visible(Files, Visible1).

entries([], _, []).
entries([File|Files], Directory, [Entry|Entries]) :-
    ( Directory == '' -> Path = File ; atomic_list_concat([Directory, /, File], Path) ),
    (   exists_directory(Path) -> atom_concat(File, /, Label), Entry = dir(Path, Label)
    ;   Entry = file(Path, File)
    ),
    entries(Files, Directory, Entries).

/* mv(+From, +To): several files go to a directory only. */
mv(From, To) :-
    names(From, Files), stands_for(To, Targets), only(Targets, To, Target),
    (   exists_directory(Target) -> into_directory(Files, Target)
    ;   Files = [File] -> rename_file(File, Target)
    ;   warn('Not a directory: ~w', [To])
    ).
into_directory([], _).
into_directory([File|Files], Directory) :-
    file_base_name(File, Base), directory_file_path(Directory, Base, New), rename_file(File, New),
    into_directory(Files, Directory).

rm(Spec) :- one_name(Spec, File), delete_file(File).

/* names(+Spec, -Names): the files there are that a pattern, a path such as a/b or a term such as
 * library(lists) stands for. A message says that there is none. */
names(Spec, Names) :-
    stands_for(Spec, Names),
    (   Names = [Name], \+ exists_file(Name), \+ exists_directory(Name)
    ->  warn('"~w" does not exist', [Name])
    ;   Names == [] -> warn('No match: ~w', [Spec])
    ;   true
    ).
stands_for(Spec, Names) :-
    (   compound(Spec), functor(Spec, _, 1) -> findall(Name, under_alias(Spec, Name), Names)
    ;   compound(Spec), Spec = _/_ -> path_segments_atom(Spec, Path), expand_file_name(Path, Names)
    ;   must_be(atomic, Spec), expand_file_name(Spec, Names)
    ).
under_alias(Spec, Name) :-
    ( Kind = file_type(directory) ; Kind = access(exist) ),
    absolute_file_name(Spec, Name, [Kind, file_errors(fail), solutions(all)]).

one_name(Spec, Name) :- names(Spec, Names), only(Names, Spec, Name).
only([], Spec, _) :- warn('No match: ~w', [Spec]).
only([Name|Names], Spec, Only) :- ( Names == [] -> Only = Name ; warn('Ambiguous: ~w', [Spec]) ).

warn(Format, Arguments) :- print_message(warning, format(Format, Arguments)), fail.

/* ----- What is shown ----- */

prolog:message(shell(directory(Directory))) --> { plain(Directory, Name) }, [ '~w'-[Name] ].
prolog:message(shell(file_set(Entries))) --> { table(Entries, Rows, Table) }, rows(Rows, Table).

/* The names stand in columns of one width, each column from the top down. */
table([], [], _) :- !.
table(Entries, Rows, table(Columns, Width)) :-
    longest(Entries, 0, Longest), line_width(Line), Columns is max(1, Line // (Longest+3)),
    Width is Line // Columns, length(Entries, Count), Height is (Count+Columns-1) // Columns,
    cut_up(Entries, Height, Parts), rows_of(Parts, Rows).

longest([], Longest, Longest).
longest([Entry|Entries], Longest0, Longest) :-
    arg(2, Entry, Label), atom_length(Label, N), Longest1 is max(Longest0, N),
    longest(Entries, Longest1, Longest).

line_width(Width) :- ( catch(tty_size(_, Width0), error(_, _), fail) -> Width = Width0 ; Width = 80 ).

cut_up([], _, []) :- !.
cut_up(Entries, Height, [Part|Parts]) :-
    first(Height, Entries, Part, Rest), cut_up(Rest, Height, Parts).
first(0, Rest, [], Rest) :- !.
first(_, [], [], []) :- !.
first(N, [Entry|Entries], [Entry|Part], Rest) :- N1 is N-1, first(N1, Entries, Part, Rest).

/* The last part may be shorter than the others. */
rows_of([[]|_], []) :- !.
rows_of(Parts, [Row|Rows]) :- heads(Parts, Row, Parts1), rows_of(Parts1, Rows).
heads([], [], []).
heads([[]|_], [], []) :- !.
heads([[Entry|Part]|Parts], [Entry|Row], [Part|Parts1]) :- heads(Parts, Row, Parts1).

rows([], _) --> [].
rows([Row|Rows], Table) --> in_row(Row, 1, Table), next_rows(Rows, Table).
next_rows([], _) --> [].
next_rows([Row|Rows], Table) --> [ nl ], rows([Row|Rows], Table).

in_row([], _, _) --> [].
in_row([Entry|Entries], Column, Table) -->
    shown(Entry), room(Entry, Column, Table), { Column1 is Column+1 }, in_row(Entries, Column1, Table).

/* What ends at the end of the line needs no room after it. */
room(_, Column, table(Column, _)) --> !, [].
room(Entry, _, table(_, Width)) -->
    { arg(2, Entry, Label), atom_length(Label, N), Room is Width-N }, [ '~|~t~*+'-[Room] ].

shown(dir(_, Label)) --> [ '~w'-[Label] ].
shown(file(Path, Label)) -->
    (   { file_style(Path, Style) }
    ->  ( { Style == url } -> [ url(Path, Label) ] ; [ ansi(Style, '~w', [Label]) ] )
    ;   [ '~w'-[Label] ]
    ).

/* The screen of a terminal is emptied, with what has been rolled out of sight. */
cls :- write(user_error, '\e[3J\e[H\e[2J\e[3J\r'), flush_output(user_error).
