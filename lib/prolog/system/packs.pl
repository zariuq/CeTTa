/* Packs: a directory with a file pack.pl and a directory prolog, whose files
 * are libraries for a program once the pack is attached. */
:- module(system_packs, [
    attach_packs/0, attach_packs/1, attach_packs/2, pack_attach/2, '$pack_detach'/2,
    '$pack_library'/1
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- multifile prolog:message//1.

/* attached(Name, Pack, Libraries): in the order in which they are searched. */
:- dynamic attached/3.

/* What is installed counts as attached from the start. It is looked for when
 * something about packs is first asked. */
:- dynamic started/0.
start :- started, !.
start :- transaction(( assertz(started), attach_installed )).

'$pack_library'(Libraries) :- start, attached(_, _, Libraries).

attach_packs :- start, attach_installed.

attach_installed :-
    (   getenv('SWIPL_PACK_PATH', Path)
    ->  atomic_list_concat(Places, :, Path),
        transaction(( retractall(user:file_search_path(pack, _)),
                      forall(member(Place, Places), assertz(user:file_search_path(pack, Place))) ))
    ;   true
    ),
    findall(Directory,
            absolute_file_name(pack('.'), Directory,
                               [file_type(directory), access(read), file_errors(fail), solutions(all)]),
            Directories),
    forall(member(Directory, Directories), attach_packs(Directory, [duplicate(keep)])).

attach_packs(Place) :- attach_packs(Place, []).

attach_packs(Place, Options) :-
    start,
    (   memberchk(replace(true), Options)
    ->  forall(attached(Name, _, _), detach(Name)), retractall(user:file_search_path(pack, _))
    ;   true
    ),
    (   \+ \+ user:file_search_path(pack, Place) -> true
    ;   asserta(user:file_search_path(pack, Place))
    ),
    (   nonvar(Place),
        absolute_file_name(Place, Directory, [file_type(directory), access(read), file_errors(fail)])
    ->  directory_files(Directory, Files),
        forall(( member(Name, Files), \+ memberchk(Name, ['.', '..']) ),
               ( directory_file_path(Directory, Name, Pack), attach(Name, Pack, Options) -> true ; true ))
    ;   true
    ).

pack_attach(Pack, Options) :-
    start,
    atomic_list_concat([Pack, '/pack.pl'], _),
    (   exists_directory(Pack) -> true ; domain_error(pack, Pack)   ),
    file_base_name(Pack, Name),
    (   attach(Name, Pack, Options) -> true ; existence_error(directory, Pack)   ).

/* Fails for a directory that is no pack, and for one that is left out. */
attach(Name, Pack, Options) :-
    atomic_list_concat([Pack, '/pack.pl'], About), access_file(About, read),
    atomic_list_concat([Pack, '/prolog'], Libraries), exists_directory(Libraries),
    (   attached(Name, Other, _), Other \== Pack
    ->  option_value(duplicate(Action), Options, warning), replaces(Action, Name, Other, Pack)
    ;   true
    ),
    transaction(( ( attached(Name, _, _) -> detach(Name) ; true ),
                  add(Name, Pack, Libraries, Options) )).

replaces(Action, Name, Other, Pack) :-
    (   Action == warning -> print_message(warning, pack(duplicate(Name, Other, Pack))), fail
    ;   Action == keep -> fail
    ;   Action == replace -> true
    ;   domain_error(option_duplicate, Action)
    ).

option_value(Option, Options, Default) :-
    (   memberchk(Option, Options) -> true ; arg(1, Option, Default)   ).

add(Name, Pack, Libraries, Options) :-
    option_value(search(Where), Options, last),
    (   Where == last -> assertz(attached(Name, Pack, Libraries))
    ;   Where == first -> asserta(attached(Name, Pack, Libraries))
    ;   domain_error(option_search, Where)
    ),
    atomic_list_concat([Libraries, '/INDEX.pl'], Index),
    (   exists_file(Index) -> autoload_path(Libraries) ; true   ),
    print_message(silent, pack(attached(Name, Pack))).

detach(Name) :-
    retract(attached(Name, _, Libraries)),
    (   retract(user:file_search_path(autoload, Libraries)) -> reload_library_index ; true   ).

/* '$pack_detach'(+Name, -Pack): Name, which was in the directory Pack, is not
 * attached any more. */
'$pack_detach'(Name, Pack) :-
    must_be(atom, Name), start,
    (   attached(Name, Pack, _) -> detach(Name) ; existence_error(pack, Name)   ).

prolog:message(pack(duplicate(Name, Other, Pack))) -->
    [ 'Package ~w already attached at ~q.'-[Name, Other], nl, '\tIgnoring version from ~q'-[Pack] ].
