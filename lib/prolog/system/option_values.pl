/* The options of a built-in, as Name(Value), Name=Value, Name alone for
 * Name(true), or a dict. Known is a list of Name-Type. Values has a value for
 * each of them, the last one that is given, or stays unbound there. What can be
 * any term comes as given(Term). Others are left alone. Errors name the
 * Predicate that got the options. */
:- module(system_option_values, ['$options'/2, '$option_values'/4, '$option'/2, '$option'/3, '$member'/2,
                                 '$append'/2, '$append'/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(pairs)).

/* '$options'(+Options, -List): a dict can stand for a list of options. */
'$options'(Options, List) :-
    (   is_list(Options) -> List = Options
    ;   is_dict(Options) -> dict_pairs(Options, _, Pairs), pair_options(Pairs, List)
    ;   must_be(list, Options)
    ).
pair_options([], []).
pair_options([Name-Value|Pairs], [Option|Options]) :-
    (   atom(Name) -> compound_name_arguments(Option, Name, [Value]) ; type_error(atom, Name)   ),
    pair_options(Pairs, Options).

'$option_values'(Options, Known, Values, Predicate) :-
    given(Options, Known, Predicate, Given, []),
    pairs_keys(Known, Names),
    last_values(Names, Given, Values).

last_values([], _, []).
last_values([Name|Names], Given, [Value|Values]) :-
    last_value(Given, Name, _, Value),
    last_values(Names, Given, Values).
last_value([], _, Value, Value).
last_value([Name-Value1|Given], Name0, Value0, Value) :-
    (   Name == Name0 -> last_value(Given, Name0, Value1, Value)
    ;   last_value(Given, Name0, Value0, Value)
    ).

given(Options, Known, Predicate, Given, Rest) :-
    (   var(Options) -> wrong(instantiation_error, Predicate)
    ;   is_dict(Options)
    ->  dict_pairs(Options, _, Pairs), of_dict(Pairs, Known, Predicate, Given, Rest)
    ;   Options == [] -> Given = Rest
    ;   Options = [Option|Options1]
    ->  of_list(Option, Known, Predicate, Given, Given1),
        given(Options1, Known, Predicate, Given1, Rest)
    ;   wrong(type_error(list, Options), Predicate)
    ).

of_dict([], _, _, Given, Given).
of_dict([Name-Value|Pairs], Known, Predicate, Given, Rest) :-
    given(Name, Value, Known, Predicate, Given, Given1),
    of_dict(Pairs, Known, Predicate, Given1, Rest).

of_list(Option, Known, Predicate, Given, Rest) :-
    (   var(Option) -> wrong(instantiation_error, Predicate)
    ;   atom(Option)
    ->  (   memberchk(Option-Type, Known), Type \== bool -> wrong(type_error(option, Option), Predicate)
        ;   given(Option, true, Known, Predicate, Given, Rest)
        )
    ;   Option = (Name=Value), atom(Name) -> given(Name, Value, Known, Predicate, Given, Rest)
    ;   compound(Option), compound_name_arguments(Option, Name, [Value])
    ->  given(Name, Value, Known, Predicate, Given, Rest)
    ;   wrong(type_error(option, Option), Predicate)
    ).

given(Name, Value0, Known, Predicate, Given, Rest) :-
    (   memberchk(Name-Type, Known)
    ->  value(Type, Value0, Value, Predicate), Given = [Name-Value|Rest]
    ;   Given = Rest
    ).

value(any, Value, given(Value), _) :- !.
value(_, Value, _, Predicate) :- var(Value), !, wrong(instantiation_error, Predicate).
value(bool, Value0, Value, Predicate) :- !,
    (   memberchk(Value0, [true, on, 1]) -> Value = true
    ;   memberchk(Value0, [false, off, 0]) -> Value = false
    ;   wrong(type_error(bool, Value0), Predicate)
    ).
value(atom, Value, Value, Predicate) :-
    (   ( atom(Value) ; Value == [] ) -> true ; wrong(type_error(atom, Value), Predicate)   ).

wrong(Formal, Predicate) :- throw(error(Formal, context(system:Predicate, _))).

/* '$option'(?Option, +Options): Option, Name(Value), is the first of a list that
 * unifies with it, or a key and its value in a dict. */
'$option'(Option, Options) :-
    (   is_dict(Options)
    ->  key_value(Option, Name, Value), get_dict(Name, Options, Value0), Value = Value0
    ;   once_member(Option, Options)
    ).

key_value(Option, Name, Value) :-
    (   var(Option) -> throw(error(instantiation_error, _))
    ;   pair(Option, Name0, Value0) -> Name = Name0, Value = Value0
    ;   throw(error(type_error('key-value', Option), _))
    ).
pair(Name-Value, Name, Value) :- !.
pair(Name=Value, Name, Value) :- !.
pair(Name:Value, Name, Value) :- !.
pair(Option, Name, Value) :- compound(Option), \+ is_dict(Option), compound_name_arguments(Option, Name, [Value]).

once_member(Option, Options) :-
    (   memberchk(Option, Options) -> true
    ;   '$skip_list'(_, Options, Rest), Rest \== [], \+ Rest = [_|_]
    ->  throw(error(type_error(list, Rest), _))
    ).

/* '$option'(?Option, +Options, +Default): here only the name of Option decides
 * which one it is; its argument is the Default if there is none. */
'$option'(Option, Options, Default) :-
    (   var(Option) -> throw(error(instantiation_error, _))
    ;   compound(Option) -> true
    ;   throw(error(type_error(compound, Option), _))
    ),
    \+ is_dict(Option), compound_name_arguments(Option, Name, [Value]),
    (   is_dict(Options)
    ->  ( get_dict(Name, Options, Value0) -> true ; Value0 = Default )
    ;   compound_name_arguments(Given, Name, [Value0]),
        ( once_member(Given, Options) -> true ; Value0 = Default )
    ),
    Value = Value0.

% The list predicates where a program has not to see library(lists).
'$member'(Element, List) :- member(Element, List).
'$append'(Lists, List) :- append(Lists, List).
'$append'(Front, Back, List) :- append(Front, Back, List).
