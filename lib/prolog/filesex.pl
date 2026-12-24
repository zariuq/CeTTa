/* Files and directories beyond the built-in predicates: how names relate,
 * copies, links, permissions, times, and whole trees of directories. */
:- module(files_ex, [relative_file_name/3, directory_file_path/3, directory_member/3,
                     make_directory_path/1, ensure_directory/1, copy_file/2, copy_directory/2,
                     delete_directory_and_contents/1, delete_directory_contents/1,
                     link_file/3, chmod/2, set_time_file/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(option)).
:- autoload(library(nb_set)).

/* relative_file_name(?Path, +File, ?Relative): Relative leads from the
 * directory of File to Path. A File that ends in a slash is a directory, and
 * so is one that Path lies in. */
relative_file_name(Path, File, Relative) :-
    nonvar(Path), !,
    absolute_file_name(Path, Path1),
    absolute_file_name(File, File1),
    atomic_list_concat(To, /, Path1),
    atomic_list_concat(From, /, File1),
    without_common(To, From, Down, Left),
    ( Left = [_|Ups0] -> maplist([_, (..)]>>true, Ups0, Ups) ; Ups = [] ),
    append(Ups, Down, Parts),
    ( Parts == [] -> Relative0 = '.' ; atomic_list_concat(Parts, /, Relative0) ),
    Relative = Relative0.
relative_file_name(Path, File, Relative) :-
    must_be(nonvar, File),
    must_be(nonvar, Relative),
    absolute_file_name(File, File1),
    ( sub_atom(File1, _, 1, 0, /) -> Directory = File1 ; file_directory_name(File1, Directory) ),
    (   sub_atom(Directory, Before, _, _, '://')
    ->  Slash is Before+2,
        sub_atom(Directory, 0, Slash, _, Scheme),
        sub_atom(Directory, Slash, _, 0, Place)
    ;   Scheme = '',
        Place = Directory
    ),
    '$host_service'(absolute_path(Place, Relative, Path1)),
    ( sub_atom(Path1, 0, 1, _, /) -> atom_concat(Scheme, Path1, Path) ; Path = Path1 ).

without_common([X|Xs], [X|Ys], Xs1, Ys1) :- !, without_common(Xs, Ys, Xs1, Ys1).
without_common(Xs, Ys, Xs, Ys).

/* make_directory_path(+Path): with the directories above it that are missing. */
make_directory_path(Path) :- exists_directory(Path), !.
make_directory_path(Path) :-
    file_directory_name(Path, Above),
    make_directory_path(Above),
    catch(make_directory(Path), Error, true),
    ( ( var(Error) ; exists_directory(Path) ) -> true ; throw(Error) ).

ensure_directory(Directory) :-
    ( exists_directory(Directory) -> true ; make_directory(Directory) ).

/* copy_file(+From, +To): To is the new file or the directory for it. A new
 * file has the permissions of From. */
copy_file(From, To) :-
    (   exists_directory(To)
    ->  file_base_name(From, Name),
        directory_file_path(To, Name, File)
    ;   File = To
    ),
    (   exists_file(File)
    ->  ( same_file(From, File) -> permission_error(overwrite, source_file, To) ; true ),
        New = false
    ;   New = true
    ),
    setup_call_cleanup(
        open(From, read, In, [type(binary)]),
        setup_call_cleanup(open(File, write, Out, [type(binary)]),
                           copy_stream_data(In, Out), close(Out)),
        close(In)),
    (   New == true
    ->  '$host_service'(file_mode(From, Mode)),
        '$host_service'(set_file_mode(File, Mode))
    ;   true
    ).

/* copy_directory(+From, +To): what is in From goes into To, which is made if
 * it does not exist. A symbolic link is copied as a link. */
copy_directory(From, To) :-
    names_in(From, Names),
    ensure_directory(To),
    forall(member(Name, Names),
           ( directory_file_path(From, Name, Old), directory_file_path(To, Name, New),
             copy_entry(Old, New) )).

copy_entry(Old, New) :- read_link(Old, Text, _), !, link_file(Text, New, symbolic).
copy_entry(Old, New) :- exists_directory(Old), !, copy_directory(Old, New).
copy_entry(Old, New) :- copy_file(Old, New).

/* Remove a directory with all that is in it. A symbolic link goes itself,
 * not what it leads to. */
delete_directory_and_contents(Directory) :- read_link(Directory, _, _), !, delete_file(Directory).
delete_directory_and_contents(Directory) :-
    delete_directory_contents(Directory),
    delete_directory(Directory).

delete_directory_contents(Directory) :-
    names_in(Directory, Names),
    forall(member(Name, Names),
           ( directory_file_path(Directory, Name, Path), delete_entry(Path) )).

delete_entry(Path) :-
    (   \+ read_link(Path, _, _), exists_directory(Path)
    ->  delete_directory_and_contents(Path)
    ;   delete_file(Path)
    ).

names_in(Directory, Names) :-
    directory_files(Directory, All),
    exclude([Name]>>memberchk(Name, ['.', '..']), All, Names).

/* directory_member(+Directory, -Member, +Options): a file or directory in
 * Directory, with recursive(true) also in those below. No directory is
 * entered twice, whatever links lead to it. */
directory_member(Directory, Member, Options) :-
    empty_nb_set(Entered),
    member_of(Directory, Member, Options, Entered).

member_of(Directory, Member, Options, Entered) :-
    entries(Directory, Options, Names),
    member(Name, Names),
    directory_file_path(Directory, Name, Path),
    (   shown(Path, Name, Options),
        Member = Path
    ;   option(recursive(true), Options),
        exists_directory(Path),
        \+ ( option(exclude_directory(Pattern), Options), wildcard_match(Pattern, Name) ),
        '$host_service'(real_path(Path, Real)),
        add_nb_set(Real, Entered, true),
        member_of(Path, Member, Options, Entered)
    ).

entries(Directory, Options, Names) :-
    option(file_errors(Errors), Options, warning),
    catch(names_in(Directory, Names0), Error, true),
    (   var(Error)
    ->  include(considered(Directory, Options), Names0, Names)
    ;   Errors == error
    ->  throw(Error)
    ;   Errors == warning
    ->  print_message(warning, Error),
        fail
    ).

considered(Directory, Options, Name) :-
    \+ ( option(hidden(false), Options), sub_atom(Name, 0, 1, _, '.') ),
    \+ ( option(follow_links(false), Options),
         directory_file_path(Directory, Name, Path), read_link(Path, _, _) ).

shown(Path, Name, Options) :-
    \+ ( option(matches(Pattern), Options), \+ wildcard_match(Pattern, Name) ),
    \+ ( option(exclude(Pattern), Options), wildcard_match(Pattern, Name) ),
    (   option(extensions(Extensions), Options)
    ->  file_name_extension(_, Extension, Name),
        memberchk(Extension, Extensions)
    ;   true
    ),
    ( option(file_type(Type), Options) -> of_type(Type, Path) ; true ),
    ( option(access(Access), Options) -> access_file(Path, Access) ; true ).

of_type(directory, Path) :- !, exists_directory(Path).
of_type(regular, Path) :- !, exists_file(Path).
of_type(Type, Path) :-
    file_name_extension(_, Extension, Path),
    system_files:extension_of(Type, Extension), !.

/* link_file(+Old, +New, +Type): Type is hard or symbolic. */
link_file(Old, New, Type) :-
    must_be(nonvar, Type),
    ( memberchk(Type, [hard, symbolic]) -> true ; domain_error(link_type, Type) ),
    '$host_service'(link_file(Old, New, Type)).

/* chmod(+File, +Mode): Mode is an integer, a name such as ugrw, suid, sgid or
 * svtx, or a list of names. +Mode adds permissions, -Mode takes them away. */
chmod(_, Spec) :- var(Spec), !, instantiation_error(Spec).
chmod(File, +Spec) :- !, mode_bits(Spec, Bits), changed_mode(File, Bits, 0).
chmod(File, -Spec) :- !, mode_bits(Spec, Bits), changed_mode(File, 0, Bits).
chmod(File, Spec) :- mode_bits(Spec, Bits), '$host_service'(set_file_mode(File, Bits)).

changed_mode(File, On, Off) :-
    '$host_service'(file_mode(File, Mode0)),
    Mode is (Mode0 \/ On) /\ \Off,
    '$host_service'(set_file_mode(File, Mode)).

mode_bits(Spec, _) :- var(Spec), !, instantiation_error(Spec).
mode_bits(Spec, Bits) :- integer(Spec), !, Bits is Spec /\ 0o7777.
mode_bits(Name, Bits) :- atom(Name), Name \== [], !, named_bits(Name, Bits).
mode_bits(Names, Bits) :-
    must_be(list(atom), Names),
    foldl([Name, B0, B]>>( named_bits(Name, B1), B is B0 \/ B1 ), Names, 0, Bits).

named_bits(suid, 0o4000) :- !.
named_bits(sgid, 0o2000) :- !.
named_bits(svtx, 0o1000) :- !.
named_bits(Name, Bits) :-
    atom_chars(Name, Chars),
    of_letters(Chars, [u-0o700, g-0o070, o-0o007], 0, Who0, Chars1),
    of_letters(Chars1, [r-0o444, w-0o222, x-0o111], 0, What, []), Chars \== [], !,
    ( Who0 =:= 0 -> Who = 0o777 ; Who = Who0 ),
    Bits is Who /\ What.
named_bits(Name, _) :- domain_error(posix_file_mode, Name).

of_letters([Char|Chars], Letters, Bits0, Bits, Rest) :-
    memberchk(Char-B, Letters), !,
    Bits1 is Bits0 \/ B,
    of_letters(Chars, Letters, Bits1, Bits, Rest).
of_letters(Chars, _, Bits, Bits, Chars).

/* set_time_file(+File, -Old, +New): the times of a file as access(T),
 * modified(T) and changed(T), and what the first two become. The time now is
 * that of the change. */
set_time_file(File, Old, New) :-
    must_be(list, New),
    '$host_service'(file_times(File, Access, Modified, Changed)),
    Times = [access(Access), modified(Modified), changed(Changed)],
    ( is_list(Old) -> maplist(old_time(Times), Old) ; Old = Times ),
    new_time(access(Access1), New, Access1),
    new_time(modified(Modified1), New, Modified1),
    (   Access1 == same, Modified1 == same
    ->  true
    ;   '$host_service'(set_file_times(File, Access1, Modified1))
    ).

old_time(Times, Time) :- ( functor(Time, Name, 1), functor(T, Name, 1), memberchk(T, Times) -> T = Time ; true ).

new_time(Option, New, Time) :-
    option(Option, New, same),
    (   ( Time == now ; Time == same ; number(Time) )
    ->  true
    ;   must_be(nonvar, Time),
        type_error(time, Time)
    ).
