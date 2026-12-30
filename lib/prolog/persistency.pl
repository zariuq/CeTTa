/* Facts that are kept in a file. Each change is written at the end of the file, so that loading it
 * repeats the changes. */
:- module(persistency, [
    (persistent)/1, current_persistent_predicate/1, db_attach/2, db_detach/0, db_attached/1, db_sync/1,
    db_sync_all/1, op(1150, fx, persistent)]).
:- autoload(library(error), [must_be/2, type_error/2, existence_error/2, permission_error/3,
                             instantiation_error/1]).
:- autoload(library(lists), [member/2, sum_list/2]).
:- autoload(library(option), [option/3]).
:- meta_predicate db_attach(:, +), db_attached(:), db_sync(:), current_persistent_predicate(:),
    db_assert(:), db_asserta(:), db_retract(:), db_retractall(:).
:- multifile prolog:message//1.

/* kept(Module, Fact, Types): what :- persistent declared, with the type of each argument. */
:- multifile kept/3.
:- dynamic kept/3.

/* db(Module, File, Sync): the file of a module. stream(Module, Stream) is there while it is open for
 * changes, known(Module, Size, Created) says how it was after the last change that the module knows,
 * and gone(Module, Count) how many of the facts in it do not hold any more. */
:- dynamic db/3, stream/2, known/3, gone/2.

/* ----- Declarations ----- */

persistent(Facts) :- throw(error(context_error(nodirective, persistent(Facts)), _)).

declared(Facts, _) --> { var(Facts), instantiation_error(Facts) }.
declared((A, B), Module) --> !, declared(A, Module), declared(B, Module).
declared(Module:Facts, _) --> !, declared(Facts, Module).
declared(Spec, Module) -->
    { ( callable(Spec), Spec \= [_|_], Spec \= _/_ -> true ; type_error(persistent_declaration, Spec) ),
      Spec =.. [Name|Fields], typed(Fields, Types), length(Fields, Arity), functor(Fact, Name, Arity),
      Fact =.. [_|Arguments], Kept = Module:Fact },
    [ (:- dynamic(Module:Name/Arity)),
      (:- multifile(persistency:kept/3)), persistency:kept(Module, Fact, Types) ],
    { Checked = persistency:checked(Types, Arguments) },
    access(assert_, Kept, (Checked, persistency:db_assert(Kept))),
    access(asserta_, Kept, (Checked, persistency:db_asserta(Kept))),
    access(retract_, Kept, (persistency:db_retract(Kept) -> true)),
    access(retractall_, Kept, persistency:db_retractall(Kept)).

access(Operation, Module:Fact, Body) -->
    { Fact =.. [Name|Arguments], atom_concat(Operation, Name, Access), Head =.. [Access|Arguments] },
    [ (Module:Head :- Body) ].

/* An argument is Name:Type, or a name alone if it can be anything. */
typed([], []).
typed([Field|Fields], [Type|Types]) :-
    ( nonvar(Field), Field = _:Type0, nonvar(Type0) -> Type = Type0 ; Type = any ),
    typed(Fields, Types).

/* checked(+Types, +Values): the error for a value that does not fit names its type. */
:- public checked/2, detach/1, db_assert/1, db_asserta/1, db_retract/1, db_retractall/1.
checked([], []).
checked([Type|Types], [Value|Values]) :-
    ( Type == any -> true ; catch(must_be(Type, Value), error(Formal, _), wrong(Formal, Type, Value)) ),
    checked(Types, Values).
wrong(type_error(_, Culprit), Type, Value) :- Culprit == Value, !, type_error(Type, Value).
wrong(domain_error(_, Culprit), Type, Value) :- Culprit == Value, !, type_error(Type, Value).
wrong(domain_error(Type, Culprit), _, _) :- !, type_error(Type, Culprit).
wrong(Formal, _, _) :- throw(error(Formal, _)).

/* current_persistent_predicate(:Name/Arity): the facts and what changes them. */
current_persistent_predicate(Module:Name/Arity) :-
    kept(Module, Fact, _), functor(Fact, Name0, Arity),
    member(Operation, ['', assert_, retract_, retractall_]), atom_concat(Operation, Name0, Name).

/* ----- Changes ----- */

/* A change is made in the module first, then in the file. */
db_assert(Module:Fact) :- up_to_date(Module), assertz(Module:Fact), note(Module, assert(Fact)).
db_asserta(Module:Fact) :- up_to_date(Module), asserta(Module:Fact), note(Module, asserta(Fact)).
db_retract(Module:Fact) :-
    up_to_date(Module), retract(Module:Fact), note(Module, retract(Fact)), add_gone(Module, 1).
db_retractall(Module:Fact) :- var(Fact), !,
    forall(kept(Module, Kept, _), db_retractall(Module:Kept)).
db_retractall(Module:Fact) :-
    up_to_date(Module), findall(x, clause(Module:Fact, true), Xs), length(Xs, Count),
    (   Count =:= 0 -> true
    ;   retractall(Module:Fact), note(Module, retractall(Fact, Count)), add_gone(Module, Count)
    ).

/* Somebody else may have written to the file. */
up_to_date(Module) :-
    ( db(Module, File, _), other_changes(Module, File) -> load_more(Module, File) ; true ).

note(Module, Change) :-
    ( db(Module, File, Sync) -> true ; existence_error(db_file, Module) ),
    opened(Module, File, Stream), write_change(Stream, Change),
    (   Sync == close -> close_file(Module)
    ;   Sync == flush -> flush_output(Stream), now_known(Module, File)
    ;   true
    ).

opened(Module, File, Stream) :-
    (   stream(Module, Stream) -> true
    ;   open(File, append, Stream, [encoding(utf8)]), assertz(stream(Module, Stream)),
        (   size_file(File, 0)
        ->  get_time(Now), write_change(Stream, created(Now)), retractall(known(Module, _, _)),
            assertz(known(Module, 0, Now))
        ;   true
        )
    ).
close_file(Module) :-
    (   retract(stream(Module, Stream))
    ->  close(Stream), ( db(Module, File, _) -> now_known(Module, File) ; true )
    ;   true
    ).

/* A variable that occurs once is _, the others have names. */
write_change(Stream, Change) :-
    \+ \+ ( term_variables(Change, Variables), term_singletons(Change, Singletons),
            named(Variables, Singletons, 0, Names),
            write_term(Stream, Change, [quoted(true), variable_names(Names)]) ),
    write(Stream, '.\n').
named([], _, _, []).
named([Variable|Variables], Singletons, I, [Name=Variable|Names]) :-
    (   Singletons = [First|Rest], First == Variable
    ->  Name = '_', Singletons1 = Rest, I1 = I
    ;   Letter is 0'A + I mod 26, Number is I // 26, Singletons1 = Singletons, I1 is I+1,
        ( Number =:= 0 -> char_code(Name, Letter) ; format(atom(Name), '~c~d', [Letter, Number]) )
    ),
    named(Variables, Singletons1, I1, Names).

/* ----- The file of a module ----- */

/* db_attach(:File, +Options): with sync(flush) each change is in the file at once, sync(close) closes
 * the file each time too, and sync(none) leaves the changes in the buffer of the stream. */
db_attach(Module:File, Options) :-
    option(sync(Sync), Options, flush), checked([oneof([close, flush, none])], [Sync]),
    (   db(Module, File0, _)
    ->  (   File0 == File -> retractall(db(Module, _, _)), assertz(db(Module, File, Sync))
        ;   permission_error(attach, db, File)
        )
    ;   load(Module, File), assertz(db(Module, File, Sync))
    ).
db_attached(Module:File) :- db(Module, File, _).

/* The module lets go of the file. Its facts are gone too, but not in the file. The module is that of
 * the text, see goal_expansion/2 below. In a goal that was put together it is the one with a file. */
db_detach :- ( findall(Module0, db(Module0, _, _), [Module]) -> true ; Module = user ), detach(Module).
detach(Module) :- forget(Module), without_facts(Module).

forget(Module) :-
    close_file(Module), retractall(db(Module, _, _)), retractall(known(Module, _, _)),
    retractall(gone(Module, _)).
without_facts(Module) :- forall(kept(Module, Fact, _), retractall(Module:Fact)).

/* db_sync(:What): see that the file and the module agree. */
db_sync(Module:What) :- ( db(Module, File, _) -> sync(What, Module, File) ; true ).
db_sync_all(What) :-
    must_be(oneof([reload, gc, gc(_), close]), What), forall(db(Module, _, _), db_sync(Module:What)).

sync(What, Module, File) :- var(What), !,
    sync(reload, Module, File), sync(gc, Module, File), sync(close, Module, File).
sync(reload, Module, File) :- !, ( other_changes(Module, File) -> load_again(Module, File) ; true ).
sync(update, Module, File) :- !, ( other_changes(Module, File) -> load_more(Module, File) ; true ).
sync(gc, Module, File) :- !, sync(gc(50), Module, File).
sync(gc(Percentage), Module, File) :- !,
    (   ( Percentage == always -> true ; much_gone(Module, Percentage) ) -> write_anew(Module, File)
    ;   true
    ).
sync(close, Module, _) :- !, close_file(Module).
sync(detach, Module, _) :- !, forget(Module).
sync(_, _, _).

much_gone(Module, Percentage) :-
    number_gone(Module, Gone),
    findall(N, ( kept(Module, Fact, _), predicate_property(Module:Fact, number_of_clauses(N)) ), Ns),
    sum_list(Ns, Facts), Gone*100 > Percentage*Facts.
number_gone(Module, Gone) :- ( gone(Module, Gone0) -> Gone = Gone0 ; Gone = 0 ).
add_gone(Module, Count) :-
    number_gone(Module, Gone0), Gone is Gone0+Count, retractall(gone(Module, _)),
    assertz(gone(Module, Gone)).

/* The facts as they are now, in a new file that takes the place of the old one. */
write_anew(Module, File) :-
    close_file(Module), atom_concat(File, '.new', New), get_time(Now),
    setup_call_cleanup(open(New, write, Stream, [encoding(utf8)]),
                       ( write_change(Stream, created(Now)),
                         forall(( kept(Module, Fact, _), clause(Module:Fact, true) ),
                                write_change(Stream, assert(Fact))) ),
                       close(Stream)),
    rename_file(New, File), retractall(gone(Module, _)), retractall(known(Module, _, _)),
    assertz(known(Module, 0, Now)), now_known(Module, File).

/* The size tells whether somebody else has written. While changes wait in a buffer it does not. */
other_changes(Module, File) :-
    \+ ( stream(Module, _), db(Module, _, none) ), size(File, Size), \+ known(Module, Size, _).
size(File, Size) :- ( exists_file(File) -> size_file(File, Size) ; Size = 0 ).
now_known(Module, File) :-
    ( retract(known(Module, _, Created)) -> true ; Created = none ), size(File, Size),
    assertz(known(Module, Size, Created)).

/* ----- Loading ----- */

load_again(Module, File) :-
    close_file(Module), retractall(known(Module, _, _)), retractall(gone(Module, _)),
    without_facts(Module), load(Module, File).

/* Only what is new, if the file is still the same one and longer. */
load_more(Module, File) :-
    close_file(Module), known(Module, Size, Created), size(File, Now),
    (   Size > 0, Now > Size, first_term(File, created(Created)) -> load(Module, File, Size)
    ;   load_again(Module, File)
    ).
first_term(File, Term) :-
    setup_call_cleanup(open(File, read, In, [encoding(utf8)]),
                       catch(read(In, First), _, fail),
                       close(In)),
    First = Term.

load(Module, File) :- load(Module, File, 0).
load(Module, File, From) :-
    (   catch(open(File, read, In, [encoding(utf8)]), error(existence_error(source_sink, _), _), fail)
    ->  setup_call_cleanup(( From > 0 -> seek(In, From, bof, _) ; true ),
                           changes(In, Module, File, 0, From),
                           close(In))
    ;   true
    ),
    now_known(Module, File).

/* changes(+In, +Module, +File, +Count, +From): COUNT terms have been read since the place From. */
changes(In, Module, File, Count, From) :-
    catch(read_term(In, Term, [module(Module)]), error(syntax_error(Error), Context), true),
    (   nonvar(Error)
    ->  ( at_the_end(Error, In) -> cut_off(File, Module, Error, Count, From)
        ; throw(error(syntax_error(Error), Context)) )
    ;   Term == end_of_file -> true
    ;   ( repeated(Term, Module) -> true ; print_message(error, persistency(illegal(File, In, Term))) ),
        Count1 is Count+1, changes(In, Module, File, Count1, From)
    ).

repeated(created(Time), Module) :-
    retractall(known(Module, _, _)), assertz(known(Module, 0, Time)).
repeated(assert(Fact), Module) :- fact(Fact, Module), assertz(Module:Fact).
repeated(asserta(Fact), Module) :- fact(Fact, Module), asserta(Module:Fact).
repeated(retract(Fact), Module) :-
    fact(Fact, Module), ( retract(Module:Fact) -> add_gone(Module, 1) ; true ).
repeated(retractall(Fact, Count), Module) :-
    fact(Fact, Module), retractall(Module:Fact), ( integer(Count) -> add_gone(Module, Count) ; true ).
fact(Fact, Module) :-
    nonvar(Fact), functor(Fact, Name, Arity), functor(Kept, Name, Arity), kept(Module, Kept, _), !.

/* The last term is not complete: the program was stopped while it wrote, or the disk was full. */
at_the_end(_, In) :- peek_code(In, Code), Code =:= -1.
cut_off(File, Module, Error, Count, From) :-
    setup_call_cleanup(open(File, read, Good, [encoding(utf8)]),
                       ( ( From > 0 -> seek(Good, From, bof, _) ; true ), skipped(Count, Good, Module),
                         stream_property(Good, position(Position)) ),
                       close(Good)),
    stream_position_data(byte_count, Position, Bytes0),
    stream_position_data(line_count, Position, Line),
    Bytes is From+Bytes0,
    print_message(warning, persistency(incomplete(File, Error, Line))),
    setup_call_cleanup(open(File, update, Out, [type(binary)]),
                       ( seek(Out, Bytes, bof, _), set_end_of_stream(Out) ),
                       close(Out)).
skipped(0, In, _) :- !, ( peek_char(In, '\n') -> get_char(In, _) ; true ).
skipped(Count, In, Module) :-
    read_term(In, _, [module(Module)]), Count1 is Count-1, skipped(Count1, In, Module).

prolog:message(persistency(illegal(File, In, Term))) -->
    { line_count(In, Line) },
    [ '~w:~w:'-[File, Line], nl, '   Persistent database ~w: ignored illegal term ~q'-[File, Term] ].
prolog:message(persistency(incomplete(File, Error, Line))) -->
    { Last is Line-1 },
    [ '~w:~w:'-[File, Line], nl, '   Persistent database ~w is incomplete (~w).'-[File, Error], nl,
      '   Truncated the file to line ~w, the last complete term.'-[Last] ].

/* ----- The text of a program ----- */

:- multifile system:term_expansion/2, system:goal_expansion/2.
:- dynamic system:term_expansion/2, system:goal_expansion/2.
system:goal_expansion(db_detach, persistency:detach(Module)) :- prolog_load_context(module, Module).
system:term_expansion((:- persistent(Facts)), Clauses) :-
    prolog_load_context(module, Module), persistency:declared(Facts, Module, Clauses, []).
