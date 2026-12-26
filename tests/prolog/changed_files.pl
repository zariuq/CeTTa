:- use_module(laws).
:- use_module(library(make)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(filesex)).
:- discontiguous law/3.

/* Files that change after they have been loaded. */

:- dynamic directory/1, minutes/1.
minutes(-9999).

/* text(+Name, +Lines): writes a file, newer than all others by a minute. */
text(Name, Lines) :-
    directory(Directory), atomic_list_concat([Directory, /, Name, '.pl'], File),
    setup_call_cleanup(open(File, write, Out), forall(member(Line, Lines), ( write(Out, Line), nl(Out) )), close(Out)),
    retract(minutes(N)), N1 is N+1, assertz(minutes(N1)), get_time(Now), Time is Now+60*N1,
    set_time_file(File, _, [modified(Time)]).
file(Name, File) :- directory(Directory), atomic_list_concat([Directory, /, Name], File).

:- multifile prolog:make_hook/2.
:- dynamic prolog:make_hook/2, hooked/2.
prolog:make_hook(When, Files) :- maplist(file_base_name, Files, Names), assertz(hooked(When, Names)), When == after.
made(Hooks) :- retractall(hooked(_, _)), make, findall(When-Names, hooked(When, Names), Hooks).
answers(X, Goal, Xs) :- catch(findall(X, Goal, Xs), error(existence_error(What, PI), _), Xs = none(What, PI)).

/* quietly(:Goal, -Messages): the warnings and errors, not printed. */
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, told/1, quiet/0.
user:message_hook(Message, Kind, _) :- quiet, memberchk(Kind, [warning, error]), assertz(told(Message)).
quietly(Goal, Messages) :-
    retractall(told(_)), setup_call_cleanup(assertz(quiet), Goal, retractall(quiet)), findall(M, told(M), Messages).
law(( text(one, ['p(1).', 'q(1).']), text(two, [':- module(two, [r/1]).', 'r(1).']), file(one, A),
     file(two, B), load_files([A, B], []), made(H0), text(one, ['p(2).', 'p(3).']), made(H1),
     answers(X, user:p(X), Ps), answers(X, user:q(X), Qs), made(H2) ), [H0, H1, Ps, Qs, H2],
    [[[before-[], after-[]], [before-['one.pl'], after-['one.pl']], [2, 3], none(procedure, q/1),
     [before-[], after-[]]]]).
law(( text(two, [':- module(two, [r/1, s/1]).', 'r(2).', 's(1).']), made(H1), answers(X, user:r(X), Rs),
     answers(X, user:s(X), Ss), text(two, [':- module(two, [s/1]).', 's(2).']), made(_),
     answers(X, user:r(X), Rs1), answers(X, user:s(X), Ss1) ), [H1, Rs, Ss, Rs1, Ss1],
    [[[before-['two.pl'], after-['two.pl']], [2], [1], none(procedure, two:r/1), [2]]]).

/* What was imported stays what was asked for. */
law(( text(three, [':- module(three, [t/1, u/1]).', 't(1).', 'u(1).']), file(three, F),
     use_module(F, [t/1]), text(three, [':- module(three, [t/1, u/1]).', 't(2).', 'u(2).']), made(H),
     answers(X, user:t(X), Ts), answers(X, user:u(X), Us),
     answers(X, three:u(X), Us1) ), [H, Ts, Us, Us1],
    [[[before-['three.pl'], after-['three.pl']], [2], none(procedure, u/1), [2]]]).
law(( text(four, ['v(1).']), file(four, F), load_files(elsewhere:F, []), text(four, ['v(2).']), made(_),
     answers(X, elsewhere:v(X), Vs), answers(X, user:v(X), Vs1) ), Vs-Vs1, [[2]-none(procedure, v/1)]).

/* An included file has the one reloaded that includes it. */
law(( text(part, ['i(1).']), text(whole, ['j(1).', ':- include(part).']), file(whole, F),
     load_files(F, []), text(part, ['i(2).', 'i(3).']), made(H), answers(X, user:i(X), Is),
     answers(X, user:j(X), Js) ), [H, Is, Js],
    [[[before-['whole.pl'], after-['whole.pl']], [2, 3], [1]]]).
law(( text(low, ['l(1).']), text(high, [':- ensure_loaded(low).', 'h(1).']), file(high, F),
     load_files(F, []), text(low, ['l(2).']), made(H), text(high, [':- ensure_loaded(low).', 'h(2).']),
     text(low, ['l(3).']), made(H1), answers(X, user:l(X), Ls),
     answers(X, user:h(X), Hs) ), [H, H1, Ls, Hs],
    [[[before-['low.pl'], after-['low.pl']],
     [before-['high.pl', 'low.pl'], after-['high.pl', 'low.pl']], [3], [2]]]).

/* What was asserted stays, what has gone from the text goes. */
law(( text(facts, [':- dynamic d/1.', 'd(1).', 'd(2).']), file(facts, F), load_files(F, []),
     assertz(user:d(9)), text(facts, [':- dynamic d/1.', 'd(1).', 'd(3).']), made(_),
     findall(X, user:d(X), Ds0), msort(Ds0, Ds), text(facts, ['other.']), made(_),
     findall(X, user:d(X), Ds1) ), Ds-Ds1, [[1, 3, 9]-[9]]).

/* A file that is no longer there. */
law(( text(gone, ['g(1).']), file(gone, F), load_files(F, []), file('gone.pl', G), delete_file(G),
     made(H), answers(X, user:g(X), Gs) ), H-Gs, [[before-[], after-[]]-[1]]).

/* One file. */
law(( text(single, ['z(1).']), file(single, F), load_files(F, []), text(single, ['z(2).']),
     make_reload_file(F), answers(X, user:z(X), Zs), text(fresh, ['y(1).']), file('fresh.pl', G),
     make_reload_file(G), answers(X, user:y(X), Ys) ), Zs-Ys, [[2]-[1]]).
law(( member(F, [_, no_such_file]), catch(make_reload_file(F), error(E, _), true) ), E,
    [instantiation_error, existence_error(source_sink, no_such_file)]).

/* Without a hook that takes care of it, the program is searched. */
law(( clause(prolog:make_hook(_, _), _, R), erase(R),
     text(lack, ['k(1) :- lacking(1).', ':- discontiguous void/3.']), file(lack, F), load_files(F, []),
     quietly(make, Ms), findall(U, ( member(check(undefined_procedures, L), Ms),
     member((user:lacking/1)-_, L), U = lacking ), Us), findall(D,
     member(check(void_declaration(user:void(_, _, _), D)), Ms), Ds) ), Us-Ds,
    [[lacking]-[discontiguous]]).

:- initialization(( tmp_file(changed, D), make_directory(D), assertz(directory(D)), call_cleanup(check_laws(changed_files), delete_directory_and_contents(D)), halt )).
