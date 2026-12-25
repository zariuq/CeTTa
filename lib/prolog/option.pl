:- module(option, [option/2, option/3, select_option/3, select_option/4, merge_options/3,
                   meta_options/3, dict_options/2]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(error)).
:- meta_predicate meta_options(1,:,?).

% An option is Name(Value,...), and Name = Value stands for Name(Value). Of several options with the
% same name and number of values the first one counts. A dict holds the options of one value.
option(Option, Options) :- found(Option, Options, Found), !, Option = Found.
option(Option, Options, Default) :-
    ( found(Option, Options, Found) -> Option = Found ; arg(1, Option, Default) ).

select_option(Option, Options, Rest) :-
    found(Option, Options, Found), !,
    without(Options, Found, Others), Option = Found, Rest = Others.
select_option(Option, Options, Rest, Default) :-
    ( found(Option, Options, Found) -> without(Options, Found, Others), Option = Found, Rest = Others
    ; arg(1, Option, Default), Rest = Options ).

% Found is the option in Options that has the name of Option.
found(Option, _, _) :- var(Option), !, instantiation_error(Option).
found(Option, Options, Found) :-
    functor(Option, Name, N), functor(Found, Name, N),
    (   is_dict(Options) -> N == 1, get_dict(Name, Options, Value), arg(1, Found, Value)
    ;   must_be(list, Options), first(Options, Found)
    ).
first([X|Xs], Found) :- ( is_option(X, Found) -> true ; first(Xs, Found) ).
is_option(Found, Found) :- !.
is_option(Name=Value, Found) :- functor(Found, Name, 1), arg(1, Found, Value).

without(Options, Found, Rest) :-
    functor(Found, Name, N),
    (   is_dict(Options) -> del_dict(Name, Options, _, Rest)
    ;   functor(Any, Name, N), leave(Options, Any, Rest)
    ).
leave([X|Xs], Any, Rest) :- ( is_option(X, Any) -> Rest = Xs ; Rest = [X|Ys], leave(Xs, Any, Ys) ).

% What New and Old have in common is that of New. The result is a dict if Old is one, else a list
% in the standard order of terms.
merge_options(New, Old, Merged) :- is_dict(Old), !, dict_of(New, Dict), put_dict(Dict, Old, Merged).
merge_options(New, Old, Merged) :- is_dict(New), !, dict_options(New, Xs), merge_options(Xs, Old, Merged).
merge_options(New, Old, Merged) :-
    must_be(list, New), must_be(list, Old),
    maplist(canonical, New, Xs), maplist(canonical, Old, Ys),
    exclude(replaced(Xs), Ys, Kept), append(Xs, Kept, All), sort(All, Merged).
canonical(X, _) :- var(X), !, instantiation_error(X).
canonical(X, Y) :- ( X = (Name=Value) -> Y =.. [Name,Value] ; Y = X ).
replaced(New, X) :- functor(X, Name, N), functor(Y, Name, N), \+ \+ memberchk(Y, New).
dict_of(New, Dict) :- ( is_dict(New) -> Dict = New ; dict_options(Dict, New) ).

% dict_options(?Dict, ?Options): the same options as a dict and as a list. A dict has no place for
% an option without a value or with several, and a list none for a key that is no name.
dict_options(Dict, Options) :-
    nonvar(Dict), !,
    must_be(dict, Dict), dict_pairs(Dict, _, Pairs), maplist(pair_option, Pairs, Options).
dict_options(Dict, Options) :-
    must_be(list, Options), maplist(option_pair, Options, Pairs), first_of_each(Pairs, [], Firsts),
    dict_pairs(Dict, _, Firsts).
pair_option(Name-Value, Option) :- must_be(atom, Name), Option =.. [Name,Value].
option_pair(Option, Name-Value) :-
    canonical(Option, X),
    ( compound(X), X =.. [Name,Value] -> true ; domain_error(option, Option) ).
first_of_each([], _, []).
first_of_each([Name-Value|Pairs], Names, Firsts) :-
    ( memberchk(Name, Names) -> Firsts = Firsts1 ; Firsts = [Name-Value|Firsts1] ),
    first_of_each(Pairs, [Name|Names], Firsts1).

% The values of these options become goals or names of the module of the caller.
meta_options(IsMeta, Module:Options0, Options) :-
    is_dict(Options0), !,
    dict_pairs(Options0, Tag, Pairs0), maplist(qualified_pair(IsMeta, Module), Pairs0, Pairs),
    dict_pairs(Options, Tag, Pairs).
meta_options(IsMeta, Module:Options0, Options) :-
    must_be(list, Options0), maplist(qualified(IsMeta, Module), Options0, Options).
qualified(IsMeta, Module, X, Y) :-
    ( one_value(X, Name, Value, New, Y0), call(IsMeta, Name) ->
      ( nonvar(Value), Value = _:_ -> Y = X ; New = Module:Value, Y = Y0 )
    ; Y = X ).
one_value(Name=Value, Name, Value, New, Name=New) :- !.
one_value(X, Name, Value, New, Y) :- compound(X), X =.. [Name,Value], Y =.. [Name,New].
qualified_pair(IsMeta, Module, Name-Value, Name-New) :-
    qualified(IsMeta, Module, Name=Value, _=New).
