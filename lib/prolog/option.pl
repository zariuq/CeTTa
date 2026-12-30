:- module(swi_option, [option/2, option/3, select_option/3, select_option/4, merge_options/3,
                       meta_options/3, dict_options/2]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(error)).
:- meta_predicate meta_options(1,:,-).

% An option is Name(Value,...), and Name = Value stands for Name(Value). Of several options with the
% same name and number of values the first one counts. A dict holds the options of one value.
option(Option, Options), is_list(Options) =>
    form(Option, Found), first(Options, Found), !, Option = Found.
option(Option, Options), is_dict(Options) =>
    of_one_value(Option, Name, Value), get_dict(Name, Options, Value).

option(Option, Options, Default), is_list(Options) =>
    form(Option, Found),
    ( first(Options, Found) -> Option = Found ; arg(1, Option, Default) ).
option(Option, Options, Default), is_dict(Options) =>
    of_one_value(Option, Name, Value),
    ( get_dict(Name, Options, Found) -> Value = Found ; Value = Default ).

select_option(Option, Options, Rest), is_list(Options) =>
    form(Option, Found), take(Options, Found, Others), !, Option = Found, Rest = Others.
select_option(Option, Options, Rest), is_dict(Options) =>
    of_one_value(Option, Name, Value), del_dict(Name, Options, Value, Rest).

select_option(Option, Options, Rest, Default), is_list(Options) =>
    form(Option, Found),
    (   take(Options, Found, Others) -> Option = Found, Rest = Others
    ;   Rest = Options, arg(1, Option, Default)
    ).
select_option(Option, Options, Rest, Default), is_dict(Options) =>
    of_one_value(Option, Name, Value),
    (   del_dict(Name, Options, Found, Others) -> Value = Found, Rest = Others
    ;   Rest = Options, Value = Default
    ).

form(Option, _) :- var(Option), !, instantiation_error(Option).
form(Option, Form) :- functor(Option, Name, N), functor(Form, Name, N).
of_one_value(Option, _, _) :- var(Option), !, instantiation_error(Option).
of_one_value(Option, Name, Value) :- compound(Option), functor(Option, Name, 1), arg(1, Option, Value).

first([X|Xs], Found) :- ( is_option(X, Found) -> true ; first(Xs, Found) ).
take([X|Xs], Found, Rest) :- ( is_option(X, Found) -> Rest = Xs ; Rest = [X|Ys], take(Xs, Found, Ys) ).
is_option(Found, Found) :- !.
is_option(Name=Value, Found) :- functor(Found, Name, 1), arg(1, Found, Value).

% What New and Old have in common is that of New. The result is a dict if Old is one, else a list
% in the standard order of terms.
merge_options(New, Old, Merged), is_list(New), is_list(Old) =>
    canonical(New, Xs), canonical(Old, Ys),
    exclude(replaced(Xs), Ys, Kept), append(Xs, Kept, All), sort(All, Merged).
merge_options(New, Old, Merged), is_dict(Old) => dict_of(New, Dict), put_dict(Dict, Old, Merged).
merge_options(New, Old, Merged), is_dict(New) => dict_options(New, Xs), merge_options(Xs, Old, Merged).
replaced(New, X) :- functor(X, Name, N), functor(Y, Name, N), \+ \+ memberchk(Y, New).
dict_of(New, Dict) :- ( is_dict(New) -> Dict = New ; dict_options(Dict, New) ).

canonical([], Ys) => Ys = [].
canonical([X|_], _), var(X) => instantiation_error(X).
canonical([Name=Value|Xs], Ys) => Y =.. [Name,Value], Ys = [Y|Ys1], canonical(Xs, Ys1).
canonical([X|Xs], Ys) => Ys = [X|Ys1], canonical(Xs, Ys1).
canonical(Rest, _) => must_be(list, Rest).

% dict_options(?Dict, ?Options): the same options as a dict and as a list. A dict has no place for
% an option without a value or with several, and a list none for a key that is no name.
dict_options(Dict, Options), nonvar(Dict) =>
    dict_pairs(Dict, _, Pairs), maplist(pair_option, Pairs, Options).
dict_options(Dict, Options), is_dict(Options) =>
    dict_pairs(Options, _, Pairs), dict_pairs(Dict, _, Pairs).
dict_options(Dict, Options) =>
    canonical(Options, Xs), maplist(option_pair, Xs, Pairs), first_of_each(Pairs, [], Firsts),
    dict_pairs(Dict, _, Firsts).
pair_option(Name-Value, Option) :- must_be(atom, Name), Option =.. [Name,Value].
option_pair(Option, Pair) :-
    ( compound(Option), Option =.. [Name,Value] -> Pair = Name-Value ; domain_error(option, Option) ).
first_of_each([], _, []).
first_of_each([Name-Value|Pairs], Names, Firsts) :-
    ( memberchk(Name, Names) -> Firsts = Firsts1 ; Firsts = [Name-Value|Firsts1] ),
    first_of_each(Pairs, [Name|Names], Firsts1).

% The values of these options become goals or names of the module of the caller.
meta_options(IsMeta, Module:Options0, Options), is_list(Options0) =>
    maplist(qualified(IsMeta, Module), Options0, Options).
meta_options(IsMeta, Module:Options0, Options), is_dict(Options0) =>
    dict_pairs(Options0, Tag, Pairs0), maplist(qualified(IsMeta, Module), Pairs0, Pairs),
    dict_pairs(Options, Tag, Pairs).
qualified(IsMeta, Module, X, Y) :-
    (   one_value(X, Name, Value, Qualified, Y0), call(IsMeta, Name)
    ->  strip_module(Module:Value, Home, Plain), Qualified = Home:Plain, Y = Y0
    ;   Y = X
    ).
one_value(Name=Value, Name, Value, New, Name=New) :- !.
one_value(Name-Value, Name, Value, New, Name-New) :- !.
one_value(X, Name, Value, New, Y) :- compound(X), X =.. [Name,Value], Y =.. [Name,New].
