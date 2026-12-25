% What is known of the texts that a program is loaded from, and goals that wait
% for its start.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

:- dynamic place/1.
:- initialization(( tmp_file(sources, D), make_directory(D), assertz(place(D)) )).

path(Name, Path) :- place(D), atomic_list_concat([D, /, Name], Path).
write_file(Name, Text) :- path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)).
name(Path, Name) :- file_base_name(Path, Name).

make_all :-
    write_file('m.pl', ":- module(sources_m, [a/1]).\n:- include('i.pl').\na(1).\na(2).\n"),
    write_file('i.pl', "b(1).\n\n:- include('j.pl').\n"),
    write_file('j.pl', "c(1).\n"),
    write_file('p.pl', "p(1).\np(2).\n"),
    write_file('q.pl', "q(1).\n:- prolog_load_context(source, F), ( source_file_property(F, reloading) -> nb_setval(again, yes) ; nb_setval(again, no) ).\n").
:- initialization(make_all).
:- initialization(( path('m.pl', M), load_files(M, [imports([a/1]), silent(true)]) )).
:- initialization(( path('p.pl', P), load_files(sources_n:P, [derived_from(P), if(true), encoding(utf8)]) )).
:- initialization(( path('q.pl', Q), load_files(Q, []) )).

property(Name, Property) :- path(Name, Path), source_file_property(Path, Property).

law((member(N, ['m.pl', 'i.pl', 'j.pl', 'p.pl', 'q.pl', 'nosuch.pl']), path(N, P), source_file(P)), N, ['m.pl', 'p.pl', 'q.pl']).
law((path('p.pl', P), atom_string(P, S), source_file(S)), x, [x]).
law((path(p, P), source_file(P)), x, []).
law((source_file(F), name(F, 'm.pl')), x, [x]).
law((source_file(F), name(F, N), memberchk(N, ['i.pl', 'j.pl'])), N, []).
law(source_file(1), x, raises(type_error(string, 1))).

law(property('m.pl', module(M)), M, [sources_m]).
law(property('p.pl', module(M)), M, []).
law(property('m.pl', load_context(M, W, O)), [M,W,O], [[user, user, [imports([a/1])]]]).
law((property('p.pl', load_context(M, W, [D|O])), D = derived_from(F), name(F, N)), [M,W,O,N], [[sources_n, user, [encoding(utf8)], 'p.pl']]).
law((property('p.pl', derived_from(F, T)), path('p.pl', F), time_file(F, T)), x, [x]).
law((property('m.pl', includes(F, T)), time_file(F, T), name(F, N)), N, ['i.pl']).
law((property('i.pl', includes(F, _)), name(F, N)), N, ['j.pl']).
law((member(I, ['i.pl', 'j.pl']), property(I, included_in(F, L)), name(F, N)), N-L, ['m.pl'-2, 'i.pl'-3]).
law(property('i.pl', load_count(N)), N, []).
law((property('m.pl', modified(T)), path('m.pl', P), time_file(P, T)), x, [x]).
law((property('m.pl', loaded(T)), get_time(Now), T =< Now, T > Now-3600), x, [x]).
law(property('m.pl', load_count(N)), N, [1]).
law(property('m.pl', source(S)), S, [file]).
law(property('m.pl', no_such(_)), x, []).
law((path(m, P), source_file_property(P, module(M))), M, [sources_m]).
law((source_file_property(F, module(sources_m)), name(F, N)), N, ['m.pl']).
law(source_file_property(library(no_such_library), _), x, []).
law(source_file_property(1, _), x, raises(type_error(string, 1))).

% The form in which libraries that look at the loaded program ask for these facts.
:- dynamic waiting/1.
waiting(1).
waiting(2).
:- initialization(( write_file('h.pl', ":- initialization(waiting(1), after_load).\n"),
    write_file('g.pl', ":- initialization(waiting(1)).\n:- initialization(waiting(2), program).\n:- include('h.pl').\n:- initialization(waiting(1), now).\n:- initialization(waiting(1), restore).\n:- initialization(waiting(1), prepare_state).\n"),
    path('g.pl', P), load_files(user:P, [silent(true)]) )).
shown(File, Name) :- ( File == (-) -> Name = File ; atom(File) -> name(File, Name) ; Name = File ).
law((system:'$init_goal'(W, _:G, F:L), name(F, N), memberchk(N, ['g.pl', 'h.pl']), shown(W, V)), V/G/N/L,
    ['g.pl'/waiting(1)/'g.pl'/1, when(program)/waiting(2)/'g.pl'/2, 'g.pl'/waiting(1)/'h.pl'/1,
     (-)/waiting(1)/'g.pl'/4, (-)/waiting(1)/'g.pl'/5, when(prepare_state)/waiting(1)/'g.pl'/6]).
law((system:'$init_goal'(when(prepare_state), M:G, _:L), M == user), G-L, [waiting(1)-6]).
law((member(N, ['m.pl', 'i.pl', 'q.pl', 'nosuch.pl']), path(N, P), system:'$time_source_file'(P, T, K), time_file(P, T)), N-K, ['m.pl'-user, 'q.pl'-user]).
law((system:'$time_source_file'(F, _, user), name(F, N), memberchk(N, ['m.pl', 'i.pl'])), N, ['m.pl']).
law((path('m.pl', P), system:'$load_context_module'(P, M, O)), M-O, [user-[imports([a/1])]]).
law((system:'$load_context_module'(F, sources_n, _), name(F, N)), N, ['p.pl']).
law((path('i.pl', P), system:'$load_context_module'(P, _, _)), x, []).
law((select_option(a(_), [a(1)], _), source_file_property(F, load_context(user, user, O)), name(F, 'option.pl'), memberchk(imports(L), O), memberchk(select_option/3, L)), x, [x]).
law((source_file_property(_, load_context(M, _, _)), module_property(M, class(system))), x, []).

% A text that is loaded again.
law((nb_getval(again, A), path('q.pl', Q), load_files(Q, []), nb_getval(again, B), property('q.pl', load_count(N))), A-B-N, [no-yes-2]).
law(property('q.pl', reloading), x, []).
law((path('p.pl', P), load_files(sources_n:P, []), property('p.pl', load_context(M, W, O))), M-W-O, [sources_n-user-[]]).

law(compiling, x, []).

% A text that is unloaded takes along what it has defined, and nothing else.
:- dynamic user:(um/1).
:- multifile user:(um/1).
unloading(File, Lines) :-
    file_name_extension(Name, _, File), atom_concat(sources_, Name, Module),
    format(atom(Header), ":- module(~w, [up/1, op(700, xfx, ~w)]).~n", [Module, Name]),
    atomic_list_concat([Header, "up(1).\nup(2).\n"|Lines], Text), write_file(File, Text),
    path(File, Path), load_files(Module:Path, []).
outcome(Goal, A) :- catch(( Goal -> A = true ; A = false ), error(E, _), A = E).
unload(Name) :- path(Name, Path), unload_file(Path).
law((unloading('u1.pl', []), path('u1.pl', P), ( source_file(P) -> A = yes ; A = no ), unload_file(P), ( source_file(P) -> B = yes ; B = no )), A-B, [yes-no]).
law((unloading('u2.pl', []), sources_t2:import(sources_u2:up/1), findall(X, sources_t2:up(X), L), unload('u2.pl'), outcome(sources_t2:up(_), A)), L-A,
    [[1, 2]-existence_error(procedure, sources_u2:up/1)]).
law((unloading('u3.pl', [":- dynamic ud/1.\nud(text).\n"]), assertz(sources_u3:ud(own)), unload('u3.pl'), findall(X, sources_u3:ud(X), L)), L, [[own]]).
law((assertz(user:um(own)), unloading('u4.pl', [":- multifile user:um/1.\nuser:um(text).\n"]), findall(X, um(X), L), unload('u4.pl'), findall(X, um(X), M)), L-M,
    [[own, text]-[own]]).
law((unloading('u5.pl', []), module_property(sources_u5, exports(L)), unload('u5.pl'), module_property(sources_u5, exports(M)), findall(F, module_property(sources_u5, file(F)), N)),
    [L, M, N], [[[up/1], [], []]]).
law((unloading('u6.pl', [":- discontiguous uc/1.\nuc(1).\n:- multifile ue/1.\nue(1).\nuf(1).\n"]), unload('u6.pl'), member(G, [uc(_), ue(_), uf(_)]), outcome(sources_u6:G, A)), A,
    [false, false, existence_error(procedure, sources_u6:uf/1)]).
law((write_file('part.pl', "ui(1).\n"), unloading('u7.pl', [":- include('part.pl').\n"]), sources_u7:ui(X), unload('u7.pl'), outcome(sources_u7:ui(_), A)), X-A,
    [1-existence_error(procedure, sources_u7:ui/1)]).
law((unloading('u8.pl', []), findall(X, ( sources_u8:up(X), unload('u8.pl') ), L)), L, [[1, 2]]).
law((unloading('u9.pl', []), unload('u9.pl'), unloading('u9.pl', []), findall(X, sources_u9:up(X), L), module_property(sources_u9, exports(M)), property('u9.pl', load_count(N))), [L, M, N],
    [[[1, 2], [up/1], 2]]).
law((unloading('u10.pl', [":- initialization(assertz(user:ran(9)), program).\n"]), started(L), unload('u10.pl'), started(M)), L-M, [[1, 2, 9]-[1, 2]]).
law((unloading('u11.pl', [":- prolog_load_context(source, F), unload_file(F).\nup(3).\n"]), findall(X, sources_u11:up(X), L), ( path('u11.pl', P), source_file(P) -> A = yes ; A = no )), L-A, [[3]-no]).
law((unloading('u12.pl', []), path(u12, P), unload_file(P), outcome(sources_u12:up(_), A)), A, [existence_error(procedure, sources_u12:up/1)]).
law((member(F, [no_such_file, f(x), "no_such_file", library(no_such_library)]), unload_file(F)), x, [x, x, x, x]).
law(unload_file(1), x, raises(type_error(string, 1))).
law((append([a], [b], L), unload_file(library(lists)), append([a], [b], M)), L-M, [[a, b]-[a, b]]).

% The facts are known from the moment when a load begins.
law((write_file('w.pl', ":- prolog_load_context(source, F), findall(M-W, source_file_property(F, load_context(M, W, _)), L), nb_setval(asked_by, L).\n"),
     path('w.pl', P), load_files(sources_w:P, []), nb_getval(asked_by, L)), L, [[sources_w-user]]).

% The goals of the program run one after the other, as often as they are asked
% for, up to the first that fails.
:- dynamic ran/1.
:- initialization(assertz(ran(1)), program).
:- initialization(( member(X, [2,3]), assertz(ran(X)) ), program).
started(Ran) :- retractall(ran(_)), initialize, findall(X, ran(X), Ran).
law(started(L), L, [[1,2]]).
law((started(_), started(L)), L, [[1,2]]).

finish :-
    place(D), directory_files(D, Names),
    forall(( member(N, Names), N \== '.', N \== '..' ), ( path(N, P), delete_file(P) )), delete_directory(D).
:- initialization(( check_laws(sources), finish, halt )).
