/* Options on a command line. A program says in a table what it takes, one list for each option:
 *   [[opt(depth), type(integer), default(3), shortflags([d]), longflags([depth]), help('...')], ...]
 * From that table the arguments are read, and a text of help is made. */
:- module(optparse, [opt_arguments/3, opt_help/2, opt_parse/4, opt_parse/5]).
:- autoload(library(error), [must_be/2, type_error/2, domain_error/2, existence_error/2]).
:- autoload(library(option), [option/3]).
:- autoload(library(lists), [append/3, list_to_set/2, member/2, reverse/2]).

/* parse_type(+Type, +Codes, -Value): reads values of a type that is not known here. */
:- multifile parse_type/3.

/* opt_arguments(+Table, -Options, -Positional): the arguments of the running program. */
opt_arguments(Table, Options, Positional) :-
    current_prolog_flag(argv, Arguments), opt_parse(Table, Arguments, Options, Positional).

opt_parse(Table, Arguments, Options, Positional) :-
    opt_parse(Table, Arguments, Options, Positional, []).

/* opt_parse(+Table, +Arguments, -Options, -Positional, +How): Positional are the arguments that
 * belong to no flag. The options that are not given come first, with their defaults. */
opt_parse(Table, Arguments, Options, Positional, How) :-
    must_be(list(atom), Arguments),
    option(allow_empty_flag_spec(Empty), How, true), rows(Table, Empty, Rows),
    findall(Flag-of(Id, Type), row_flag(Rows, Flag, Id, Type), Flags),
    taken(Arguments, Flags, Given, Positional0),
    option(duplicated_flags(Keep), How, keeplast), kept(Keep, Given, Kept),
    findall(Id, member(Id-_, Kept), Ids0), sort(Ids0, Ids),
    defaults(Rows, Ids, Defaults), append(Defaults, Kept, All),
    option(output_functor(Functor), How, 'OPTION'), as_options(All, Functor, Options0),
    Options = Options0, Positional = Positional0.

row_flag(Rows, Flag, Id, Type) :-
    member(row(Id, Short, Long, Type, _, _, _), Rows), ( member(Flag, Short) ; member(Flag, Long) ).

defaults([], _, []).
defaults([row(Id, _, _, _, Default, _, _)|Rows], Ids, Defaults) :-
    (   memberchk(Id, Ids) -> Defaults = Defaults1
    ;   ( Default = is(Value) -> true ; true ), Defaults = [Id-Value|Defaults1]
    ),
    defaults(Rows, Ids, Defaults1).

kept(Keep, Given, Kept) :-
    (   Keep == keepall -> Kept = Given
    ;   Keep == keepfirst -> firsts(Given, [], Kept)
    ;   Keep == keeplast -> reverse(Given, Back), firsts(Back, [], Kept0), reverse(Kept0, Kept)
    ;   domain_error(keep_flag, Keep)
    ).
firsts([], _, []).
firsts([Id-Value|Given], Seen, Firsts) :-
    (   memberchk(Id, Seen) -> firsts(Given, Seen, Firsts)
    ;   Firsts = [Id-Value|Firsts1], firsts(Given, [Id|Seen], Firsts1)
    ).

as_options([], _, []).
as_options([Id-Value|Pairs], Functor, [Option|Options]) :-
    (   ( var(Functor) ; Functor == 'OPTION' ) -> Option =.. [Id, Value]
    ;   Option =.. [Functor, Id, Value]
    ),
    as_options(Pairs, Functor, Options).

/* ----- The arguments ----- */

taken([], _, [], []).
taken([Argument|Arguments], Flags, Given, Positional) :-
    (   flag(Argument, Flag, Text)
    ->  meant(Flag, Text, Arguments, Flags, Id, Value, Arguments1),
        Given = [Id-Value|Given1], Positional = Positional1
    ;   Arguments1 = Arguments, Given = Given1, Positional = [Argument|Positional1]
    ),
    taken(Arguments1, Flags, Given1, Positional1).

/* flag(+Argument, -Flag, -Text): Text is is(Value) where the value stands in the same argument, and
 * none otherwise. What does not begin like a flag belongs to none. */
flag(Argument, Flag, Text) :-
    atom_codes(Argument, [0'-, First|Codes]),
    (   First == 0'- -> long_flag(Codes, Flag, Text)
    ;   code_type(First, alpha), char_code(Flag, First),
        (   Codes == [] -> Text = none
        ;   Codes = [0'=|_] -> throw(error(syntax_error('disallowed: <shortflag>=<value>'), _))
        ;   atom_codes(Value, Codes), Text = is(Value)
        )
    ).
long_flag(Codes, Flag, Text) :-
    Codes = [First|_], code_type(First, alpha), name(Codes, Name, Rest),
    ( Rest == [] -> Text = none ; Rest = [0'=|Codes1], atom_codes(Value, Codes1), Text = is(Value) ),
    atom_codes(Flag, Name).
name([Code|Codes], [Code|Name], Rest) :-
    ( Code == 0'- ; Code == 0'_ ; code_type(Code, alpha) ), !, name(Codes, Name, Rest).
name(Rest, [], Rest).

/* meant(+Flag, +Text, +Arguments, +Flags, -Id, -Value, -Rest): the option of a flag and its value.
 * A truth value needs none, and --no-flag says false; for the other types the next argument is the
 * value where the flag has none of its own. */
meant(Flag, Text, Arguments, Flags, Id, Value, Rest) :-
    (   Text == none, atom_concat('no-', Flag1, Flag), memberchk(Flag1-of(Id0, boolean), Flags)
    ->  Id = Id0, Value = false, Rest = Arguments
    ;   memberchk(Flag-of(Id0, Type), Flags)
    ->  Id = Id0,
        (   Text = is(Value0) -> Rest = Arguments, value(Type, Flag, Value0, Value)
        ;   Type == boolean
        ->  (   Arguments = [Next|Rest0], truth(Next) -> Value = Next, Rest = Rest0
            ;   Value = true, Rest = Arguments
            )
        ;   ( Arguments = [Value0|Rest] -> true ; Value0 = '', Rest = [] ),
            value(Type, Flag, Value0, Value)
        )
    ;   existence_error(commandline_option, Flag)
    ).
truth(true).
truth(false).

value(Type, Flag, Text, Value) :-
    catch(read_as(Type, Text, Value), Error, ( no_value(Type, Flag, Text), throw(Error) )), !.
value(Type, Flag, Text, _) :- no_value(Type, Flag, Text), type_error(flag_value, Type).

no_value(Type, Flag, Text) :-
    format("~nERROR: flag '~w': expected atom parsable as ~w, found '~w' ~n", [Flag, Type, Text]).

read_as(Type, Text, Value) :-
    (   Type == atom -> Value = Text
    ;   Type == term -> atom_to_term(Text, Value, _)
    ;   Type == boolean -> truth(Text), Value = Text
    ;   atom_codes(Text, Codes),
        (   Type == integer -> number_codes(Value, Codes), integer(Value)
        ;   Type == float -> number_codes(Value, Codes), float(Value)
        ;   parse_type(Type, Codes, Value)
        )
    ).

/* ----- The table ----- */

/* rows(+Table, +Empty, -Rows): the table is looked at before anything is read. An option has the row
 * row(Id, Short, Long, Type, Default, Meta, Help), where Default is is(Value) or none. Empty says
 * whether an option may have no flag. */
rows(Table, Empty, Rows) :-
    ( ground(Table) -> true ; refused(instantiation_error, 'option spec must be ground') ),
    distinct(Table, Specs),
    findall(Flags, ( member(Spec, Specs), spec_flags(Spec, Flags) ), Flagss),
    (   repeated(Flagss, Flag) -> refused(domain_error(unique_atom, Flag), 'ambiguous flag')
    ;   true
    ),
    (   member(Spec1, Specs), member(Part, Spec1), functor(Part, Name, _), \+ part(Name)
    ->  refused(domain_error(opt_spec, Name), 'unknown opt spec')
    ;   true
    ),
    findall(Ids, ( member(Spec2, Specs), spec_ids(Spec2, Ids) ), Idss),
    (   repeated(Idss, Twice) -> refused(domain_error(unique_atom, Twice), _, 'ambiguous id', [])
    ;   member(Spec3, Specs), \+ memberchk(opt(_), Spec3)
    ->  refused(domain_error(unique_atom, Spec3), _, 'opt(id) missing', [])
    ;   true
    ),
    rows_of(Specs, Empty, Rows).

distinct([], []).
distinct([Spec|Specs], Set) :- must_be(list, Spec), all_lists(Specs), list_to_set([Spec|Specs], Set).
all_lists([]).
all_lists([Spec|Specs]) :- must_be(list, Spec), all_lists(Specs).

part(opt).
part(shortflags).
part(longflags).
part(meta).
part(type).
part(default).
part(help).

spec_flags(Spec, Flags) :-
    flags(shortflags(_), Spec, Short), flags(longflags(_), Spec, Long), append(Short, Long, Flags0),
    list_to_set(Flags0, Flags).
spec_ids(Spec, Ids) :- findall(Id, member(opt(Id), Spec), Ids0), sort(Ids0, Ids).

/* repeated(+Lists, -Element): the first element that another list has too. */
repeated(Lists, Element) :-
    findall(X, ( member(List, Lists), member(X, List) ), Xs), msort(Xs, Sorted), twice(Sorted, Twice),
    Twice \== [], member(Element, Xs), memberchk(Element, Twice), !.
twice([X, Y|Xs], Twice) :- !, ( X == Y -> Twice = [X|Twice1] ; Twice = Twice1 ), twice([Y|Xs], Twice1).
twice(_, []).

rows_of([], _, []).
rows_of([Spec|Specs], Empty, [row(Id, Short, Long, Type, Default, Meta, Help)|Rows]) :-
    memberchk(opt(Id), Spec), flags(shortflags(_), Spec, Short), flags(longflags(_), Spec, Long),
    (   Empty \== true, Short == [], Long == []
    ->  refused(domain_error(unique_atom, _), _, 'no flag specified for option \'~w\'', [Id])
    ;   member(Flag, Short), atom_length(Flag, Length), Length > 1
    ->  refused(domain_error(short_flag, Flag), _, 'option \'~w\': flag too long to be short', [Id])
    ;   functors(Spec, Functors), msort(Functors, Sorted), twice(Sorted, [_|_])
    ->  refused(domain_error(unique_functor, _), _, 'duplicate spec in option \'~w\'', [Id])
    ;   true
    ),
    ( memberchk(type(Type), Spec) -> true ; Type = term ),
    (   memberchk(default(Value), Spec), Value \== '_'
    ->  ( Type == term -> true ; must_be(Type, Value) ), Default = is(Value)
    ;   there_is(Type), Default = none
    ),
    ( memberchk(meta(Meta), Spec) -> true ; Meta = '' ),
    ( memberchk(help(Help), Spec) -> true ; Help = '' ),
    rows_of(Specs, Empty, Rows).

flags(Part, Spec, Flags) :-
    (   memberchk(Part, Spec) -> arg(1, Part, Flags0), findall(Flag, member(Flag, Flags0), Flags)
    ;   Flags = []
    ).
functors([], []).
functors([Part|Parts], [Name/Arity|Functors]) :- functor(Part, Name, Arity), functors(Parts, Functors).

/* A type that is not known is an error, though there is no default to be looked at. */
there_is(term) :- !.
there_is(Type) :-
    catch(must_be(Type, _), error(Formal, Context), true),
    ( nonvar(Formal), Formal = existence_error(_, _) -> throw(error(Formal, Context)) ; true ).

refused(Formal, Message) :- throw(error(Formal, context(validate_opts_spec/1, Message))).
refused(Formal, Where, Format, Arguments) :-
    format(atom(Message), Format, Arguments), throw(error(Formal, context(Where, Message))).

/* ----- The text of help ----- */

/* opt_help(+Table, -Help): a line for each option that has flags: the long ones, the short ones, the
 * type with the default, and what it is for. */
opt_help(Table, Help) :-
    rows(Table, true, Rows), lines(Rows, Lines, 0, Long, 0, Short, 0, Kind),
    texts(Lines, columns(Long, Short, Kind), Texts), atomic_list_concat(Texts, Help0),
    Help = Help0.

/* The columns are as wide as their longest flag, list of flags and type. */
lines([], [], Long, Long, Short, Short, Kind, Kind).
lines([row(_, [], [], _, _, _, _)|Rows], Lines, Long0, Long, Short0, Short, Kind0, Kind) :- !,
    lines(Rows, Lines, Long0, Long, Short0, Short, Kind0, Kind).
lines([Row|Rows], [line(Longs, Shorts, Kinds, Help)|Lines], Long0, Long, Short0, Short, Kind0, Kind) :-
    Row = row(_, ShortFlags, LongFlags, Type, Default, Meta, Help),
    dashed(LongFlags, --, Longs), dashed(ShortFlags, -, Shorts0),
    atomic_list_concat(Shorts0, ',', Shorts), ( Default = is(Value) -> true ; Value = '_' ),
    (   Meta == '' -> format(atom(Kinds), '~w=~w', [Type, Value])
    ;   format(atom(Kinds), '~w:~w=~w', [Meta, Type, Value])
    ),
    widest(Longs, Long0, Long1), widest([Shorts], Short0, Short1), widest([Kinds], Kind0, Kind1),
    lines(Rows, Lines, Long1, Long, Short1, Short, Kind1, Kind).
dashed([], _, []).
dashed([Flag|Flags], Dash, [Dashed|Dasheds]) :-
    atom_concat(Dash, Flag, Dashed), dashed(Flags, Dash, Dasheds).
widest([], Width, Width).
widest([Text|Texts], Width0, Width) :-
    atom_length(Text, Length), Width1 is max(Width0, Length), widest(Texts, Width1, Width).

texts([], _, []).
texts([line(Longs, Shorts, Kinds, Help)|Lines], Columns, [Text|Texts]) :-
    Columns = columns(Width1, Width2, Width3),
    Next1 is Width1+2, Next2 is Width2+2, Next3 is Width3+2, Column is Next1+Next2+Next3+2,
    filled(Longs, ', ', Width1, ',\n', Long),
    (   ( atom(Help), Help \== [] ; string(Help) )
    ->  Width is max(40, 80-Column), atomic_list_concat(Words, ' ', Help),
        format(atom(Break), '~n~t~*|', [Column]), filled(Words, ' ', Width, Break, Text1)
    ;   format(atom(Break), '~n~t~*|', [Column]), atomic_list_concat(Help, Break, Text1)
    ),
    format(atom(Text), '~w~t~*+~w~t~*+~w~t~*+~w~n',
        [Long, Next1, Shorts, Next2, Kinds, Next3, Text1]),
    texts(Lines, Columns, Texts).

/* filled(+Words, +Between, +Width, +Break, -Text): as many words on each line as there is room for,
 * where only a blank is counted between two of them. */
filled([], _, _, _, '') :- !.
filled([Word|Words], Between, Width, Break, Text) :-
    atom_length(Word, Length), fill(Words, Length, line(Between, Width, Break), Pieces),
    atomic_list_concat([Word|Pieces], Text).
fill([], _, _, []).
fill([Word|Words], At, Line, [Before, Word|Pieces]) :-
    Line = line(Between, Width, Break), atom_length(Word, Length), At1 is At+1+Length,
    ( At1 =< Width -> Before = Between, At2 = At1 ; Before = Break, At2 = Length ),
    fill(Words, At2, Line, Pieces).
