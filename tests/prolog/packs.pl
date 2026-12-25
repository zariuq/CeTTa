% Packs: directories with a file pack.pl and a directory prolog of libraries.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- multifile user:message_hook/3, user:file_search_path/2.
:- dynamic user:message_hook/3, user:file_search_path/2, said/1, place/1, made/1.

:- initialization(( tmp_file(packs, D), make_directory(D), assertz(place(D)) )).
path(Name, Path) :- place(D), atomic_list_concat([D, /, Name], Path).
directory(Name) :- path(Name, Path), make_directory(Path), asserta(made(Path)).
file(Name, Text) :-
    path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)), asserta(made(Path)).

pack(Where, Name, Library) :-
    atomic_list_concat([Where, /, Name], P), directory(P),
    atom_concat(P, '/pack.pl', About), file(About, "name(whatever).\nversion('1.0.0').\n"),
    atom_concat(P, '/prolog', L), directory(L),
    atomic_list_concat([L, /, Library, '.pl'], F), file(F, "").
:- initialization(( directory(a), pack(a, one, one_a), pack(a, two, two_a), pack(a, three, three_a),
                    directory('a/no_libraries'), file('a/no_libraries/pack.pl', ""),
                    directory('a/no_pack'), directory('a/no_pack/prolog'), file('a/a_file', ""),
                    directory(b), pack(b, one, one_b), pack(b, four, four_b) )).

% The packs in the order in which their libraries are searched.
packs(Names) :-
    place(D), atom_concat(D, /, Prefix),
    findall(Name,
            ( absolute_file_name(library('.'), L, [file_type(directory), solutions(all), file_errors(fail)]),
              atom_concat(Prefix, Name0, L), atom_concat(Name, '/prolog', Name0) ),
            Names).
sorted(Names) :- packs(Names0), msort(Names0, Names).
found(Library, Name) :-
    absolute_file_name(library(Library), F, [file_type(prolog), access(read), file_errors(fail)]), path('', P), atom_concat(P, Name, F).
places(Names) :-
    findall(Name, ( user:file_search_path(pack, P), atom(P), path('', D), atom_concat(D, Name, P) ), Names).
saying(Goal, Said) :-
    retractall(said(_)),
    setup_call_cleanup(asserta((user:message_hook(M, Kind, _) :- Kind \== silent, assertz(said(M)))), Goal,
                       retract((user:message_hook(_, _, _) :- _))),
    findall(M, retract(said(M)), Said).
attach(Name) :- attach(Name, []).
attach(Name, Options) :- path(Name, P), attach_packs(P, Options).
fresh(Name) :- attach(Name, [replace(true)]).
one(Name) :- one(Name, []).
one(Name, Options) :- path(Name, P), pack_attach(P, Options).

law((fresh(a), sorted(L)), L, [['a/one', 'a/three', 'a/two']]).
law((fresh(a), found(one_a, F)), F, ['a/one/prolog/one_a.pl']).
law((fresh(a), found(one_b, F)), F, []).
law((fresh(a), places(L)), L, [[a]]).
law((fresh(a), attach(b, [duplicate(keep)]), places(L)), L, [[b, a]]).

% A pack whose name is taken.
law((fresh(a), saying(attach(b), [pack(duplicate(one, A, B))]), path('a/one', A), path('b/one', B), sorted(L)), L,
    [['a/one', 'a/three', 'a/two', 'b/four']]).
law((fresh(a), saying(attach(b, [duplicate(keep)]), S), sorted(L)), S-L, [[]-['a/one', 'a/three', 'a/two', 'b/four']]).
law((fresh(a), saying(attach(b, [duplicate(replace)]), S), sorted(L)), S-L, [[]-['a/three', 'a/two', 'b/four', 'b/one']]).
law((fresh(a), attach(b, [duplicate(foo)])), x, raises(domain_error(option_duplicate, foo))).
law((fresh(a), attach(b, [replace(true)]), sorted(L), places(P)), L-P, [['b/four', 'b/one']-[b]]).

% Which is searched first. To attach a pack again gives it its place anew.
law((fresh(a), one('b/four'), packs(L), last(L, P)), P, ['b/four']).
law((fresh(a), one('b/four', [search(last)]), packs(L), last(L, P)), P, ['b/four']).
law((fresh(a), one('b/four', [search(first)]), packs([P|_])), P, ['b/four']).
law((fresh(a), packs([P|_]), one(P), packs(L), last(L, Q), ( P == Q -> A = yes ; A = no )), A, [yes]).
law((fresh(a), one('b/four', [search(foo)])), x, raises(domain_error(option_search, foo))).
law((fresh(a), one('b/four'), attach(a, [search(first)]), packs(L), last(L, P)), P, ['b/four']).

% One pack.
law((fresh(b), one('a/two'), sorted(L)), L, [['a/two', 'b/four', 'b/one']]).
law((fresh(b), path('a/one', P), saying(catch(pack_attach(P, []), error(existence_error(directory, P), _), true), S), length(S, N)), N, [1]).
law((fresh(b), one('a/one', [duplicate(replace)]), sorted(L)), L, [['a/one', 'b/four']]).
law((path('a/no_libraries', P), catch(pack_attach(P, []), error(existence_error(directory, P), _), true)), x, [x]).
law((path('a/no_pack', P), catch(pack_attach(P, []), error(existence_error(directory, P), _), true)), x, [x]).
law((path('a/a_file', P), catch(pack_attach(P, []), error(domain_error(pack, P), _), true)), x, [x]).
law(pack_attach(no_such_directory, []), x, raises(domain_error(pack, no_such_directory))).
law(pack_attach(_, []), x, raises(instantiation_error)).

% Directories that hold none, and are not there.
law((fresh('a/one'), packs(L)), L, [[]]).
law((fresh(no_such_directory), packs(L)), L, [[]]).
law(attach_packs(_), x, [x]).
% A directory that cannot be read has no packs, but it is one of their places.
law((directory(closed), path(closed, C), chmod(C, []), attach_packs(C), chmod(C, urwx), places(P), once(member(X, P))), X, [closed]).

% The packs of all the places that are known, and of those that the environment names.
law((unsetenv('SWIPL_PACK_PATH'), fresh(none), path(a, A), path(b, B), assertz(user:file_search_path(pack, A)),
     assertz(user:file_search_path(pack, B)), saying(attach_packs, S), sorted(L)), S-L, [[]-['a/one', 'a/three', 'a/two', 'b/four']]).
law((fresh(none), path(b, B), setenv('SWIPL_PACK_PATH', B), attach_packs, sorted(L), places(P)), L-P, [['b/four', 'b/one']-[b]]).
law((path(a, A), path(b, B), atomic_list_concat([B, A], :, P), setenv('SWIPL_PACK_PATH', P), fresh(none), attach_packs, sorted(L)), L,
    [['a/three', 'a/two', 'b/four', 'b/one']]).

% Directories that belong to the user, and what they are called.
law((path(data, X), setenv('XDG_DATA_HOME', X), directory(data), absolute_file_name(user_app_data(x), F, [file_errors(fail)])), F, []).
law((path(data, X), setenv('XDG_DATA_HOME', X), directory('data/swi-prolog'), absolute_file_name(user_app_data(x), F, [file_errors(fail)]),
     path('', D), atom_concat(D, N, F)), N, ['data/swi-prolog/x']).
law((path(data, X), setenv('XDG_CONFIG_HOME', X), member(A, [user_app_config, app_config, app_preferences, user_profile]), T =.. [A, x],
     absolute_file_name(T, F, [file_errors(fail)]), path('', D), atom_concat(D, N, F)), A-N,
    [user_app_config-'data/swi-prolog/x', app_config-'data/swi-prolog/x', app_preferences-'data/swi-prolog/x', user_profile-'data/swi-prolog/x']).

:- initialization(( check_laws(packs),
                    forall(retract(made(P)), ( exists_directory(P) -> delete_directory(P) ; delete_file(P) )), place(D), delete_directory(D), halt )).
