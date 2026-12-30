/* Settings of a program: values with a name in a module, a type and a default. The program declares
 * them, its user changes them, and what was changed can be saved in a file and loaded again. */
:- module(settings, [
    setting/4, setting/2, set_setting/2, set_setting_default/2, restore_setting/1, current_setting/1,
    setting_property/2, load_settings/1, load_settings/2, save_settings/0, save_settings/1,
    list_settings/0, list_settings/1, convert_setting_text/3]).
:- autoload(library(error), [must_be/2, is_of_type/2, type_error/2, instantiation_error/1]).
:- meta_predicate
    setting(:, +, +, +), setting(:, ?), set_setting(:, +), set_setting_default(:, +),
    restore_setting(:), current_setting(:).

/* declared(Name, Module, Type, Default, Comment, File, Line): a directive, as a clause of the text it
 * stands in, so that it goes with the text. */
:- multifile declared/7.
:- dynamic declared/7.

/* A value other than the default, and a default other than the declared one. A value can be there
 * before its declaration, when a file of settings is loaded first. */
:- dynamic stored/3, default/3.

/* The file that save_settings/0 writes, and whether the program has set a value. */
:- dynamic default_file/1, modified/0.

/* ----- Declaring ----- */

setting(Spec, Type, Default, Comment) :-
    split(Spec, Module, Name),
    (   '$own_directive'(setting(_, _, _, _)) -> true
    ;   throw(error(context_error(nodirective, setting(Module:Name, Type, Default, Comment)), _))
    ),
    must_be(atom, Name), source_location(File, Line),
    (   declared(Name, Module, Type0, Default0, _, File0, Line0), File0 \== File,
        \+ ( Type0 =@= Type, Default0 =@= Default )
    ->  format(string(Where), "Already defined at: ~w:~w", [File0, Line0]),
        throw(error(permission_error(redefine, setting, Module:Name), context(Where, _)))
    ;   evaluated(Default, Type, Value), check(Type, Value),
        text_to_string(Comment, Text), atom_string(Atom, Text),
        compile_aux_clauses([settings:declared(Name, Module, Type, Default, Atom, File, Line)])
    ).

/* The module and the name in it, either of which may be unknown. */
split(Spec, Module, Name) :-
    (   nonvar(Spec), Spec = Module0:Spec0
    ->  ( nonvar(Spec0), Spec0 = _:_ -> split(Spec0, Module, Name) ; Module = Module0, Name = Spec0 )
    ;   Name = Spec
    ).

/* known(?Name, ?Module, -Type, -Default): once for each setting, although several texts may declare it
 * in the same way. */
known(Name, Module, Type, Default) :-
    (   atom(Name), atom(Module) -> declared(Name, Module, Type, Default, _, _, _), !
    ;   declared(Name, Module, Type, Default, _, File, Line),
        once(declared(Name, Module, _, _, _, File1, Line1)), File1-Line1 == File-Line
    ).

/* ----- Values ----- */

/* The default of a setting, computed when it is asked for. */
default_value(Name, Module, Type, Default, Value) :-
    ( default(Name, Module, Value0) -> Value = Value0 ; evaluated(Default, Type, Value) ).

/* evaluated(+Default, +Type, -Value): env(Name) and env(Name, Default) stand for a variable of the
 * environment, a sum for the joined parts of an atom, and any other expression for a number, if the
 * type asks for one. The elements of a list are defaults themselves if they have a type. */
evaluated(Default, _, Value) :- var(Default), !, Value = Default.
evaluated(env(Name), Type, Value) :- !,
    environment(Name, Text), convert_setting_text(Type, Text, Value).
evaluated(env(Name, Default), Type, Value) :- !,
    ( getenv(Name, Text) -> convert_setting_text(Type, Text, Value) ; Value = Default ).
evaluated(A+B, atom, Value) :- !, joined(A+B, Parts, []), atomic_list_concat(Parts, Value).
evaluated(List, list(Type), Values) :- is_list(List), !, all_evaluated(List, Type, Values).
evaluated(Expression, Type, Value) :-
    compound(Expression), Expression \= [_|_], computed(Type, Kind), !,
    with_numbers(Expression, Plain), number_of(Kind, Plain, Value).
evaluated(Value, _, Value).

all_evaluated([], _, []).
all_evaluated([Default|Defaults], Type, [Value|Values]) :-
    evaluated(Default, Type, Value), all_evaluated(Defaults, Type, Values).

environment(Name, Text) :-
    (   getenv(Name, Text0) -> Text = Text0
    ;   throw(error(existence_error(environment_variable, Name), _))
    ).

joined(Part, _, _) :- var(Part), !, instantiation_error(Part).
joined(A+B, Parts0, Parts) :- !, joined(A, Parts0, Parts1), joined(B, Parts1, Parts).
joined(env(Name), [Text|Parts], Parts) :- !, environment(Name, Text).
joined(env(Name, Default), [Text|Parts], Parts) :- !,
    ( getenv(Name, Text0) -> Text = Text0 ; Text = Default ).
joined(Part, [Part|Parts], Parts).

/* The types whose defaults are expressions. */
computed(integer, integer).
computed(nonneg, integer).
computed(float, float).
computed(between(Low, High), Kind) :- ( ( float(Low) ; float(High) ) -> Kind = float ; Kind = integer ).

number_of(integer, Expression, Value) :- Value is round(Expression).
number_of(float, Expression, Value) :- Value is float(Expression).

/* The expression with the numbers that the environment has. */
with_numbers(Expression, Expression) :- \+ compound(Expression), !.
with_numbers(env(Name), Value) :- !, environment(Name, Text), convert_setting_text(number, Text, Value).
with_numbers(env(Name, Default), Value) :- !,
    ( getenv(Name, Text) -> convert_setting_text(number, Text, Value) ; Value = Default ).
with_numbers(Expression, Plain) :-
    compound_name_arguments(Expression, Name, Args0), all_with_numbers(Args0, Args),
    compound_name_arguments(Plain, Name, Args).
all_with_numbers([], []).
all_with_numbers([A0|As0], [A|As]) :- with_numbers(A0, A), all_with_numbers(As0, As).

/* A value that is outside of a range or a set, or no list, is a type error for the type as declared. */
check(Type, _) :- var(Type), !, instantiation_error(Type).
check(list(Type), Values) :- is_list(Values), !, check_all(Values, Type).
check(Type, Value) :-
    catch(must_be(Type, Value), error(Error, Context), wrong(Error, Context, Type)).
wrong(Error, Context, Type) :-
    (   Error = domain_error(Domain, Value), Domain == Type -> type_error(Type, Value)
    ;   Error = type_error(list, Value), Type = list(_) -> type_error(Type, Value)
    ;   throw(error(Error, Context))
    ).
check_all([], _).
check_all([Value|Values], Type) :- check(Type, Value), check_all(Values, Type).

/* convert_setting_text(+Type, +Text, -Value): a text from the environment or a user. */
convert_setting_text(atom, Text, Text) :- !, check(atom, Text).
convert_setting_text(boolean, Text, Text) :- !, check(boolean, Text).
convert_setting_text(Type, Text, Value) :- Type \== nonneg, computed(Type, Kind), !,
    term_to_atom(Term, Text), number_of(Kind, Term, Value0), check(Type, Value0), Value = Value0.
convert_setting_text(Type, Text, Value) :- term_to_atom(Value, Text), check(Type, Value).

/* setting(:Name, ?Value). A value that was loaded is there without a declaration. */
setting(Spec, Value) :-
    split(Spec, Module, Name),
    (   atom(Name), atom(Module), stored(Name, Module, Value0) -> Value = Value0
    ;   known(Name, Module, Type, Default)
    *-> value(Name, Module, Type, Default, Value0), Value = Value0
    ;   nonvar(Name), atom(Module) -> throw(error(existence_error(setting, Module:Name), _))
    ).

value(Name, Module, Type, Default, Value) :-
    (   stored(Name, Module, Value0) -> Value = Value0
    ;   default_value(Name, Module, Type, Default, Value)
    ).

current_setting(Spec) :- split(Spec, Module, Name), known(Name, Module, _, _).

setting_property(Module:Name, Property) :-
    known(Name, Module, Type, Default), property(Property, Name, Module, Type, Default).

property(type(Type), _, _, Type, _).
property(default(Value), Name, Module, Type, Default) :-
    default_value(Name, Module, Type, Default, Value).
property(comment(Comment), Name, Module, _, _) :-
    once(declared(Name, Module, _, _, Comment0, _, _)), Comment = Comment0.
property(source(Place), Name, Module, _, _) :-
    once(declared(Name, Module, _, _, _, File, Line)), Place = File:Line.

/* ----- Changes ----- */

/* The setting that a change is about. */
named(Spec, Module, Name) :-
    split(Spec, Module, Name),
    ( var(Name) -> instantiation_error(Name) ; atom(Name) -> true ; type_error(atom, Name) ).

set_setting(Spec, Value) :-
    named(Spec, Module, Name),
    (   known(Name, Module, Type, Default) -> true
    ;   throw(error(existence_error(setting, Name), _))
    ),
    default_value(Name, Module, Type, Default, Usual),
    (   Value == Usual -> set_modified, restored(Name, Module, Usual)
    ;   stored(Name, Module, Old), subsumes_term(Value, Old) -> Value = Old
    ;   check(Type, Value), value(Name, Module, Type, Default, Old),
        store(Name, Module, Value), set_modified, changed(Module:Name, Old, Value)
    ).

restore_setting(Spec) :-
    named(Spec, Module, Name),
    (   known(Name, Module, Type, Default)
    ->  default_value(Name, Module, Type, Default, Usual), restored(Name, Module, Usual)
    ;   true
    ).

restored(Name, Module, Usual) :-
    (   retract(stored(Name, Module, Old)) -> set_modified, changed(Module:Name, Old, Usual)
    ;   true
    ).

store(Name, Module, Value) :-
    retractall(stored(Name, Module, _)), assertz(stored(Name, Module, Value)).
set_modified :- ( modified -> true ; assertz(modified) ).

/* Who listens is told of the change. */
changed(Setting, Old, New) :-
    (   Old == New -> true
    ;   module_property(broadcast, file(_)) -> broadcast:broadcast(settings(changed(Setting, Old, New)))
    ;   true
    ).

set_setting_default(Spec, Expression) :-
    named(Spec, Module, Name),
    (   known(Name, Module, Type, Default) -> true
    ;   throw(error(existence_error(setting, Module:Name), _))
    ),
    ( var(Expression), \+ is_of_type(Type, Expression) -> instantiation_error(Expression) ; true ),
    evaluated(Expression, Type, Value),
    retractall(default(Name, Module, _)), retractall(stored(Name, Module, _)),
    (   evaluated(Default, Type, Value0), Value0 == Value -> true
    ;   assertz(default(Name, Module, Value))
    ),
    set_modified.

/* ----- Files ----- */

load_settings(File) :- load_settings(File, []).
load_settings(Spec, _) :-
    must_be(ground, Spec),
    (   absolute_file_name(Spec, File, [access(read), file_errors(fail)])
    ->  setup_call_cleanup(open(File, read, In), load_terms(In, File), close(In))
    ;   absolute_file_name(Spec, File, [access(write), file_errors(fail)]) -> true
    ;   File = none
    ),
    ( ( default_file(_) ; File == none ) -> true ; assertz(default_file(File)) ).

/* What cannot be read or is no setting is reported, and the rest is loaded. */
load_terms(In, File) :-
    repeat,
    read_term(In, Term, [syntax_errors(dec10), term_position(Position)]),
    (   Term == end_of_file -> !
    ;   catch(load_term(Term), Error, report(Error, File, Position)), fail
    ).

/* The message names the place of the term, which is undone when the next one is read. */
report(Error, File, Position) :-
    stream_position_data(line_count, Position, Line), b_setval('$reading', File:Line),
    print_message(warning, Error).

load_term(Term) :-
    (   nonvar(Term), Term = setting(Spec, Value), nonvar(Spec), Spec = Module:Name,
        atom(Module), atom(Name)
    ->  true
    ;   type_error(setting, Term)
    ),
    (   known(Name, Module, Type, Default)
    ->  default_value(Name, Module, Type, Default, Usual),
        (   Value == Usual -> true
        ;   check(Type, Value), store(Name, Module, Value), changed(Module:Name, Usual, Value)
        )
    ;   store(Name, Module, Value)
    ).

save_settings :-
    (   \+ modified -> true
    ;   default_file(File) -> save_settings(File)
    ;   throw(error(context_error(settings, no_default_file), _))
    ).
save_settings(Spec) :-
    absolute_file_name(Spec, File, [access(write)]), get_time(Now),
    setup_call_cleanup(open(File, write, Out),
        (   format_time(string(Date), '%a %b %e %T %Y', Now, posix),
            format(Out, "/*  Saved settings~n    Date: ~w~n*/~n~n", [Date]), save_all(Out)
        ), close(Out)).

save_all(Out) :-
    known(Name, Module, Type, Default), value(Name, Module, Type, Default, Value),
    default_value(Name, Module, Type, Default, Usual), Value \=@= Usual,
    property(comment(Comment), Name, Module, Type, Default), split_string(Comment, "\n", "", Lines),
    nl(Out), save_comment(Lines, Out),
    format(Out, "setting(~q:~q, ~W).~n",
        [Module, Name, Value, [quoted(true), priority(999)]]),
    fail.
save_all(_).

save_comment([], _).
save_comment([Line|Lines], Out) :- format(Out, "%\t~w~n", [Line]), save_comment(Lines, Out).

/* ----- A table ----- */

/* Those of a module, or Module:Name, where either may be unknown. */
list_settings :- list_settings(_).
list_settings(Spec) :-
    ( Spec = Module:Name -> true ; Module = Spec ),
    rule, format("Name~t~26|Value (*=modified) Comment~n"), rule,
    (   known(Name, Module, Type, Default), value(Name, Module, Type, Default, Value),
        default_value(Name, Module, Type, Default, Usual), ( Value =@= Usual -> Mark = '' ; Mark = * ),
        property(comment(Comment), Name, Module, Type, Default),
        format("~w ~t~26|~q~w ~t~15+~w~n", [Module:Name, Value, Mark, Comment]), fail
    ;   true
    ).
rule :- format("~`=t~72|~n").
