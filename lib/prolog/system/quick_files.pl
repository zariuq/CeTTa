/* Quick load files. The loader writes the sentences of a text, as the expansions left
 * them, and reads them back. Here is what decides when, and the head of such a file:
 * a line that names the format, and
 *     source(File, Time, [File-Hash, ...])
 * with the text it was made of and all that went into it. The files are named from the
 * directory of the text, so that a file can move together with them, or without them. A
 * file that was to be elsewhere has the whole name of its text. */
:- module(system_quick_files, [qcompile/1, qcompile/2, '$quick_file'/4, '$quick_done'/3]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- autoload(library(readutil)).
:- meta_predicate qcompile(:), qcompile(:, +).

qcompile(Files) :- qcompile(Files, []).
qcompile(Files, Options0) :-
    '$options'(Options0, Options),
    (   memberchk(include(What), Options) -> must_be(oneof([user]), What), Mode = whole ; Mode = always   ),
    findall(Option, ( member(Option, Options), \+ Option = include(_), \+ Option = qcompile(_) ), Others),
    load_files(Files, [if(true), qcompile(Mode)|Others]).

/* '$quick_file'(+Load, +Spec, +Path, +Mode): the loader is about to read the text at Path,
 * for which Spec was given. It can do so from the quick load file. Mode says when to make
 * one that is not there. One that is there, but older than its text, is made again. */
'$quick_file'(Load, Spec, Stream, _) :- \+ atom(Stream), !,
    head(Stream, source(_, Time, _)),
    '$quick_from'(Load, Stream, Spec, Time).
'$quick_file'(Load, Spec, Path, Mode) :-
    (   file_name_extension(Base, qlf, Path) -> Quick = Path, text(Base, Source)
    ;   Source = Path, base(Path, Base), file_name_extension(Base, qlf, Quick)
    ),
    (   Mode = to(Other) -> make(Load, Source, Other)
    ;   memberchk(Mode, [always, whole]) -> make(Load, Source, Quick)
    ;   Path \== Quick, names_text(Spec, Path) -> true
    ;   current_prolog_flag(source, true), exists_file(Source) -> '$load_from'(Load, Source)
    ;   \+ exists_file(Quick) -> wanted(Mode, Load, Source, Quick)
    ;   opened(Quick, Stream, source(File, Time, Hashes))
    ->  file_directory_name(Quick, Directory), place(File, Directory, Text),
        (   up_to_date(Hashes, Text) -> '$quick_from'(Load, Stream, Text, Time)
        ;   close(Stream), make(Load, Text, Quick)
        )
    ;   \+ exists_file(Source) -> throw(error(syntax_error(quick_load_file), file(Quick, 1, 0, 0)))
    ;   is_ours(Quick) -> make(Load, Source, Quick)
    ;   '$load_from'(Load, Source)
    ).

base(Path, Base) :- file_name_extension(Base, _, Path).
text(Base, Source) :-
    member(Extension, [pl, prolog]), file_name_extension(Base, Extension, Source), exists_file(Source), !.
text(Base, Source) :- file_name_extension(Base, pl, Source).
/* Whoever names the text itself gets the text. */
names_text(Spec, Path) :- atomic(Spec), !, file_base_name(Spec, Name), file_base_name(Path, Name).
names_text(Spec, Path) :-
    compound(Spec), compound_name_arguments(Spec, _, Arguments), last(Arguments, Last), names_text(Last, Path).

wanted(auto, Load, Source, Quick) :- !, make(Load, Source, Quick).
wanted(large, Load, Source, Quick) :- size_file(Source, Size), Size > 102400, !, make(Load, Source, Quick).
wanted(_, _, _, _).

/* The text is loaded, and the file is made on the way if there can be one. */
make(Load, Source, Quick) :-
    '$load_from'(Load, Source),
    (   access_file(Quick, write),
        tmp_name(Quick, Part),
        catch(open(Part, write, Stream, [type(binary)]), error(_, _), fail)
    ->  '$quick_to'(Load, Stream)
    ;   true
    ).
tmp_name(Quick, Part) :-
    current_prolog_flag(pid, Process), flag('$quick_files', N, N+1),
    format(atom(Part), "~w.~w.~w", [Quick, Process, N]).

/* '$quick_done'(+Stream, +Source, +Files): the text was loaded to its end. The file takes
 * its name when it is whole. */
'$quick_done'(Stream, Source, Files) :-
    stream_property(Stream, file_name(Part)), close(Stream),
    call_cleanup(finish(Part, Source, Files), ( exists_file(Part) -> delete_file(Part) ; true )).
finish(Part, Source, Files) :-
    file_name_extension(Part1, _, Part), file_name_extension(Quick, _, Part1), tmp_name(Quick, New),
    file_directory_name(Source, Directory), file_base_name(Source, Name0),
    absolute_file_name(Quick, Whole), file_directory_name(Whole, Place),
    (   Place == Directory -> Name = Name0 ; Name = Source   ),
    time_file(Source, Time),
    findall(File-Hash, ( member(File, [Name0|Files]), place(File, Directory, Path), hash(Path, Hash) ), Hashes0),
    sort(Hashes0, Hashes),
    setup_call_cleanup(open(New, write, Out, [type(binary)]),
        ( title(Title), format(Out, "~w~n", [Title]), fast_write(Out, source(Name, Time, Hashes)),
          setup_call_cleanup(open(Part, read, In, [type(binary)]), copy_stream_data(In, Out), close(In)) ),
        close(Out)),
    rename_file(New, Quick).

title("CeTTa Prolog quick load file 1").
opened(Quick, Stream, Head) :-
    open(Quick, read, Stream, [type(binary)]),
    (   catch(head(Stream, Head), error(syntax_error(_), _), fail) -> true ; close(Stream), fail   ).
head(Stream, Head) :-
    (   titled(Stream) -> true ; throw(error(syntax_error(quick_load_file), _))   ),
    fast_read(Stream, Head).
titled(Stream) :-
    title(Title), string_codes(Title, Codes), append(Codes, [0'\n], Line),
    \+ ( member(C, Line), \+ get_byte(Stream, C) ).
/* Only what this system has made is ever made again without being asked for. SWI-Prolog
 * gives its own files the same extension. */
is_ours(Quick) :- setup_call_cleanup(open(Quick, read, Stream, [type(binary)]), titled(Stream), close(Stream)).

/* What went into it is as it was, or is not there to tell. */
up_to_date(Files, Text) :-
    file_directory_name(Text, Directory),
    \+ ( member(File-Hash, Files), place(File, Directory, Path), exists_file(Path), \+ hash(Path, Hash) ).
place(File, Directory, Path) :-
    (   is_absolute_file_name(File) -> Path = File ; directory_file_path(Directory, File, Path)   ).
hash(Path, Hash) :- read_file_to_string(Path, Text, [encoding(octet)]), variant_sha1(Text, Hash).
