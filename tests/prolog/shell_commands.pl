:- use_module(laws).
:- use_module(library(shell)).
:- use_module(library(filesex)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Commands on files and directories that a user types at the prompt. */

/* at(+Files, :Goal): the goal runs in a new directory that holds the files. A name with a / at its
 * end is a directory. */
:- meta_predicate at(+, 0).
at(Files, Goal) :-
    tmp_file(commands, Place), make_directory(Place), working_directory(Old, Place),
    call_cleanup(( maplist(new_file, Files), once(Goal) ),
        ( working_directory(_, Old), delete_directory_and_contents(Place) )).
new_file(Name) :-
    (   atom_concat(Directory, /, Name) -> make_directory(Directory)
    ;   open(Name, write, Out), write(Out, Name), close(Out)
    ).

/* here(-Name): the directory where the goals run now, seen from the new one. */
here(Name) :-
    working_directory(Now, Now), atom_concat(Now1, /, Now), file_base_name(Now1, Base),
    ( sub_atom(Base, _, _, _, commands) -> Name = place ; Name = Base ).
in(File, Text) :- open(File, read, In), read_string(In, _, Text), close(In).

/* said(:Goal, -Result, -Lines): what a command says. */
:- meta_predicate said(0, -, -).
:- dynamic heard/2.
said(Goal, Result, Texts) :-
    asserta(heard(on, on)),
    ( catch(Goal, error(E, _), true) -> ( nonvar(E) -> Result = E ; Result = yes ) ; Result = no ),
    retractall(heard(on, _)), findall(Text, retract(heard(said, Text)), Texts).
:- multifile user:message_hook/3.
user:message_hook(_, Kind, Lines) :-
    Kind \== silent, heard(on, _),
    with_output_to(string(Text), ( current_output(Out), print_message_lines(Out, '', Lines) )),
    assertz(heard(said, Text)).

/* The files of a directory, without the hidden ones. */
law(( at(['b.txt', 'a.pl', 'd/', '.hidden', 'B', '10', '9', 'd/x', 'd/y.pl'], ( said(ls, A, B),
     said(ls(d), C, D), said(ls('a*'), E, F), said(ls('d/*'), G, H), said(ls("b.txt"), I, J),
     said(ls('.h*'), K, L) )) ), [A-B, C-D, E-F, G-H, I-J, K-L],
    [[yes-["10      9       B       a.pl    b.txt   d/      \n"], yes-["x      y.pl   \n"],
     yes-["a.pl   \n"], yes-["d/x       d/y.pl    \n"], yes-["b.txt   \n"], yes-[".hidden   \n"]]]).
law(( at([a, b], ( said(ls(x), A, B), said(ls('x*'), C, D),
     said(ls(library(no_such_library_here)), E, F), said(ls(_), G, H),
     said(ls([a, b]), I, J) )) ), [A-B, C-D, E-F, G-H, I-J],
    [[no-["\"x\" does not exist\n"], no-["No match: x*\n"],
     no-["No match: library(no_such_library_here)\n"], instantiation_error-[],
     type_error(atomic, [a, b])-[]]]).
law(( at(['d/'], said(ls(d), A, B)) ), A-B, [yes-["\n"]]).
/* They stand in columns, each from the top down. */
names(N, Length, Names) :-
    findall(F, ( between(1, N, I), format(atom(F), "~`x~t~w~*|", [I, Length]) ), Names).
law(( member(N-Length, [9-6, 10-17, 3-33, 2-90, 45-2]), names(N, Length, Names),
     at(Names, said(ls, yes, [Text])), split_string(Text, "\n", "", Lines), length(Lines, Count),
     Lines = [First|_], split_string(First, "", " ", [First1]) ), N-Length-Count-First1,
    [9-6-3-"~t1       ~t3       ~t5       ~t7       ~t9",
     10-17-4-"~t1                 ~t3                 ~t6                 ~t9",
     3-33-3-"~t1                                     ~t3", 2-90-3-"~t1",
     45-2-6-"~t1    ~t14   ~t19   ~t23   ~t28   ~t32   ~t37   ~t41   ~t5"]).

/* From one directory to another. */
law(( at(['d/', 'd/e/', f, 'g1/', 'g2/'], ( cd(d), here(A), cd(e), here(B), cd('../..'), here(C),
     said(cd(no), D, E), said(cd('g*'), F, G), said(cd('zz*'), H, I), said(cd(f), J, K),
     said(cd(_), L, M), cd('g2*'), here(N) )) ), [A, B, C, D-E, F-G, H-I, J-K, L-M, N],
    [[d, e, place, no-["\"no\" does not exist\n"], no-["Ambiguous: g*\n"], no-["No match: zz*\n"],
     existence_error(directory, f)-[], instantiation_error-[], g2]]).
law(( at(['d/', 'e/'], ( pushd(d), here(A), pushd('../e'), here(B),
     said(( popd, here(C), popd, here(D) ), yes, _), said(popd, E, F),
     said(pushd(no), G, H) )) ), [A, B, C, D, E-F, G-H],
    [[d, e, d, place, no-["Directory stack empty\n"], no-["\"no\" does not exist\n"]]]).
law(( at(['d/'], ( cd(d), said(pwd, yes, [T]), working_directory(D, D), format(string(S), "~w~n", [D]),
     ( T == S -> R = same ; R = T-S ) )) ), R, [same]).
law(( at(['d/'], ( pushd(d), said(popd, yes, [T]), working_directory(D0, D0), atom_concat(D, /, D0),
     format(string(S), "~w~n", [D]), ( T == S -> R = same ; R = T-S ) )) ), R, [same]).

/* Files get another name or another place. */
law(( at([a, b, 'd/', 'x.pl', 'y.pl'], ( mv(a, c), in(c, A), mv(c, d), in('d/c', B), mv('*.pl', d),
     said(ls, _, C), said(ls(d), _, D), mv(d, e), said(ls, _, E) )) ), [A, B, C, D, E],
    [["a", "a", ["b    d/   \n"], ["c      x.pl   y.pl   \n"], ["b    e/   \n"]]]).
law(( at([a, b, 'd/', 'e/'], ( said(mv(no, x), A, B), said(mv('{a,b}', x), C, D),
     said(mv(a, '{d,e}'), E, F), said(mv(a, 'z*'), G, H), said(mv(a, 'no/x'), I, J),
     said(mv([a], d), K, L), said(mv(a, _), M, N),
     said(ls, _, O) )) ), [A-B, C-D, E-F, G-H, I-J, K-L, M-N, O],
    [[no-["\"no\" does not exist\n"], no-["Not a directory: x\n"], no-["Ambiguous: {d,e}\n"],
     no-["No match: z*\n"], existence_error(file, a)-[], type_error(atomic, [a])-[],
     instantiation_error-[], ["a    b    d/   e/   \n"]]]).
law(( at([a, b, c, 'd/', 'd/e'], ( rm(a), rm('b*'), said(rm(no), A, B), said(rm('n*'), C, D),
     said(rm('*'), E, F), said(rm(d), G, H), said(rm(_), I, J),
     said(ls, _, K) )) ), [A-B, C-D, E-F, G-H, I-J, K],
    [[no-["\"no\" does not exist\n"], no-["No match: n*\n"], no-["Ambiguous: *\n"],
     permission_error(delete, file, d)-[], instantiation_error-[], ["c    d/   \n"]]]).

/* A term of the search path stands for the directories and the files there are. */
:- multifile user:file_search_path/2.
:- dynamic user:file_search_path/2.
places(Names) :-
    working_directory(D, D), retractall(user:file_search_path(places, _)),
    forall(member(N, Names), ( atom_concat(D, N, P), assertz(user:file_search_path(places, P)) )).
law(( at(['d/', 'd/a', 'd/b/', 'd/b/c'], ( places([d]), said(ls(places('.')), A, B),
     said(ls(places(b)), C, D), said(ls(places(no)), E, F), mv(places(a), n), rm(places('b/c')),
     said(ls('*'), _, G), cd(places(b)), here(H), said(ls, _, I) )) ), [A-B, C-D, E-F, G, H, I],
    [[yes-["a    b/   \n"], yes-["c   \n"], no-["No match: places(no)\n"], ["d/   n    \n"], b,
     ["\n"]]]).
law(( at(['d/', 'd/a', 'e/', 'e/a'], ( places([d, e]), said(cd(places('.')), A, B),
     said(rm(places(a)), C, D) )) ), [A-B, C-D],
    [[no-["Ambiguous: places(.)\n"], no-["Ambiguous: places(a)\n"]]]).

/* How a file is shown may be said. */
:- multifile shell:file_style/2.
:- dynamic shell:file_style/2.
law(( member(F, ['a.pl', "a.pl", 'd/x.prolog', a, 'a.txt', '']),
     findall(S, shell:file_style(F, S), Ss) ), F-Ss,
    ['a.pl'-[url], "a.pl"-[url], 'd/x.prolog'-[url], a-[], 'a.txt'-[], ''-[]]).
law(( assertz(shell:file_style('./a.txt', bold)), at(['a.txt'], said(ls, yes, T)),
     retract(shell:file_style('./a.txt', bold)) ), T, [["a.txt   \n"]]).

/* The shell that is used, and one that ends at once. */
law(( ( getenv('SHELL', Old) -> true ; Old = '/bin/sh' ), findall(X,
     ( member(X0, ['/bin/true', '/no/such/shell', '']), setenv('SHELL', X0), shell_command(X) ), Xs),
     setenv('SHELL', Old) ), Xs, [['/bin/true', '/bin/sh', '/bin/sh']]).
law(( ( getenv('SHELL', Old) -> true ; Old = '/bin/sh' ), findall(X,
     ( member(X, ['/bin/true', '/bin/false']), setenv('SHELL', X), shell ), Xs),
     setenv('SHELL', Old) ), Xs, [['/bin/true', '/bin/false']]).

/* The screen is emptied on the terminal, not in the output of the program. */
law(( tmp_file_stream(File, Out, [encoding(utf8)]), stream_property(Error, alias(user_error)),
     set_stream(Out, alias(user_error)), with_output_to(string(S), cls),
     set_stream(Error, alias(user_error)), close(Out), in(File, T), delete_file(File) ), S-T,
    [""-"\u001B[3J\u001B[H\u001B[2J\u001B[3J\r"]).

:- initialization(( check_laws(shell_commands), halt )).
