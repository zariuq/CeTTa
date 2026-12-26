/* Predicates of Quintus Prolog. */
:- module(quintus, [
    unix/1, abs/2, sin/2, cos/2, tan/2, log/2, log10/2, pow/3, ceiling/2, floor/2, round/2, acos/2,
    asin/2, atan/2, atan2/3, sign/2, sqrt/2, genarg/3, no_style_check/1, otherwise/0, simple/1,
    current_stream/3, stream_position/3, skip_line/0, skip_line/1, compile/1, atom_char/2,
    midstring/3, midstring/4, midstring/5, midstring/6, raise_exception/1, on_exception/3,
    prolog_flag/2, date/1]).
:- meta_predicate on_exception(+, 0, 0), compile(:).

/* unix(+Action): argv has numbers for the arguments that read as numbers. */
unix(system(Command)) :- shell(Command).
unix(shell(Command)) :- shell(Command).
unix(access(File, 0)) :- access_file(File, read).
unix(cd(Directory)) :- working_directory(_, Directory).
unix(args(Arguments)) :- current_prolog_flag(os_argv, Arguments).
unix(argv(Arguments)) :- current_prolog_flag(os_argv, Arguments0), with_numbers(Arguments0, Arguments).
with_numbers([], []).
with_numbers([Atom|Atoms], [Argument|Arguments]) :-
    ( atom_number(Atom, Number) -> Argument = Number ; Argument = Atom ),
    with_numbers(Atoms, Arguments).

otherwise.

abs(X, Y) :- Y is abs(X).
sin(X, Y) :- Y is sin(X).
cos(X, Y) :- Y is cos(X).
tan(X, Y) :- Y is tan(X).
log(X, Y) :- Y is log(X).
log10(X, Y) :- Y is log10(X).
pow(X, Y, Z) :- Z is X ** Y.
ceiling(X, Y) :- Y is ceiling(X).
floor(X, Y) :- Y is floor(X).
round(X, Y) :- Y is round(X).
sqrt(X, Y) :- Y is sqrt(X).
acos(X, Y) :- Y is acos(X).
asin(X, Y) :- Y is asin(X).
atan(X, Y) :- Y is atan(X).
atan2(Y, X, Z) :- Z is atan2(Y, X).
sign(X, Y) :- Y is sign(X).

genarg(N, Term, Argument) :- arg(N, Term, Argument).
simple(Term) :- ( atomic(Term) -> true ; var(Term) ).
atom_char(Char, Code) :- char_code(Char, Code).

prolog_flag(Flag, Value) :-
    current_prolog_flag(Flag, Value0), ( Flag == version -> version(Value0, Value) ; Value = Value0 ).
version(Number, Text) :-
    Major is Number // 10000, Minor is Number // 100 mod 100, Patch is Number mod 100,
    current_prolog_flag(arch, Machine),
    format(atom(Text0), 'SWI-Prolog ~w.~w.~w (~w)', [Major, Minor, Patch, Machine]),
    (   current_prolog_flag(compiled_at, Date) -> atomic_list_concat([Text0, ': ', Date], Text)
    ;   Text = Text0
    ).

date(date(Year, Month, Day)) :-
    get_time(Stamp), stamp_date_time(Stamp, date(Year, Month, Day, _, _, _, _, _, _), local).

no_style_check(single_var) :- !, style_check(-singleton).
no_style_check(Style) :- style_check(-Style).

/* current_stream(?Object, ?Mode, ?Stream): Object is the file, the number that the system has for a
 * stream without one, or []. */
current_stream(Object, Mode, Stream) :-
    stream_property(Stream, mode(Mode0)), ( Mode0 == read -> Mode = read ; Mode = write ),
    (   stream_property(Stream, file_name(File)) -> Object = File
    ;   stream_property(Stream, file_no(Number)) -> Object = Number
    ;   Object = []
    ).
stream_position(Stream, Old, New) :-
    stream_property(Stream, position(Old)), set_stream_position(Stream, New).

skip_line :- skip(0'\n).
skip_line(Stream) :- skip(Stream, 0'\n).

compile(Files) :- consult(Files).

/* midstring(?ABC, ?B, ?AC, ?LengthA, ?LengthB, ?LengthC): B stands in ABC, and AC is the rest. ABC may
 * be unbound if B and AC are known. */
midstring(ABC, B, AC) :- midstring(ABC, B, AC, _, _, _).
midstring(ABC, B, AC, LengthA) :- midstring(ABC, B, AC, LengthA, _, _).
midstring(ABC, B, AC, LengthA, LengthB) :- midstring(ABC, B, AC, LengthA, LengthB, _).
midstring(ABC, B, AC, LengthA, LengthB, LengthC) :-
    (   var(ABC)
    ->  atom_length(AC, _), atom_length(B, LengthB), sub_atom(AC, 0, LengthA, LengthC, A),
        sub_atom(AC, LengthA, LengthC, 0, C), atomic_list_concat([A, B, C], ABC)
    ;   sub_atom(ABC, LengthA, LengthB, LengthC, B), sub_atom(ABC, 0, LengthA, _, A),
        sub_atom(ABC, _, LengthC, 0, C), atom_concat(A, C, AC)
    ).

raise_exception(Term) :- throw(Term).
on_exception(Term, Goal, Recover) :- catch(Goal, Term, Recover).
