/* What reading a source tells about the terms in it. */
:- module(prolog_source, [valid_term_position/2]).
:- autoload(library(error)).
:- autoload(library(pairs)).

/* valid_term_position(@Term, @Position): Term can have been read with this
 * layout, as the option subterm_positions/1 of read_term/2 reports it. An
 * unbound part says nothing about its subterm. A part that contradicts its
 * subterm is an error, and a wrong number of parts fails. */
valid_term_position(Term, Position) :-
    valid(Position, Term, 0, infinite), !.

valid(Position, _, _, _) :-
    var(Position), !.
valid(Position, Term, Min, Max) :-
    extent(Position, From, To),
    within(From, To, Min, Max),
    written(Position, Term), !,
    valid_parts(Position, Term, Min, Max).
valid(_, Term, _, _) :-
    existence_error(matching_rule, Term).

extent(From-To, From, To).
extent(string_position(From, To), From, To).
extent(brace_term_position(From, To, _), From, To).
extent(list_position(From, To, _, _), From, To).
extent(term_position(From, To, _, _, _), From, To).
extent(dict_position(From, To, _, _, _), From, To).
extent(parentheses_term_position(From, To, _), From, To).
extent(quasi_quotation_position(From, To, _, _, _), From, To).

within(From, To, Min, Max) :-
    integer(From),
    integer(To),
    Min =< From,
    From =< To,
    ( Max == infinite -> true ; To =< Max ).

/* The terms that each kind of layout can be of. */
written(_-_, Term) :- \+ compound(Term), \+ string(Term).
written(string_position(_, _), Term) :- is_of_type(text, Term).
written(brace_term_position(_, _, _), Term) :- compound(Term), Term = {_}.
written(list_position(_, _, _, _), Term) :- compound(Term), Term = [_|_].
written(term_position(_, _, _, _, _), _).
written(dict_position(_, _, _, _, _), Term) :- is_dict(Term).
written(parentheses_term_position(_, _, _), _).
written(quasi_quotation_position(_, _, _, _, _), _).

valid_parts(brace_term_position(From, To, Position), {Term}, _, _) :-
    valid(Position, Term, From, To).
valid_parts(parentheses_term_position(From, To, Position), Term, _, _) :-
    valid(Position, Term, From, To).
valid_parts(_-_, _, _, _).
valid_parts(string_position(_, _), _, _, _).
valid_parts(quasi_quotation_position(_, _, _, _, _), _, _, _).
valid_parts(list_position(From, To, Positions, End), List, Min, Max) :-
    valid_elements(Positions, List, Rest, From, To),
    (   End == none
    ->  ( var(Positions) -> true ; Rest == open -> true ; Rest == rest([]) )
    ;   Rest = rest(Tail) -> valid(End, Tail, Min, Max)
    ;   true
    ).
valid_parts(term_position(From, To, NameFrom, NameTo, Positions), Term, Min, Max) :-
    (   compound(Term), arg(1, Term, _)
    ->  functor(Term, Name, Arity)
    ;   compound_name_arity(Term, Name, Arity)
    ),
    valid(NameFrom-NameTo, Name, Min, Max),
    valid_arguments(Positions, 0, Arity, Term, From, To).
valid_parts(dict_position(From, To, TagFrom, TagTo, Positions), Dict, Min, Max) :-
    dict_pairs(Dict, Tag, Pairs),
    valid(TagFrom-TagTo, Tag, Min, Max),
    (   var(Positions)
    ->  true
    ;   position_keys(Positions, Keyed0),
        keysort(Keyed0, Keyed),
        valid_pairs(Keyed, Pairs, From, To)
    ).

/* What follows the elements that have a position. */
valid_elements(Positions, _, open, _, _) :-
    var(Positions), !.
valid_elements([], List, rest(List), _, _).
valid_elements([Position|Positions], List, Rest, From, To) :-
    nonvar(List),
    List = [X|List1],
    valid(Position, X, From, To),
    valid_elements(Positions, List1, Rest, From, To).

valid_arguments(Positions, _, _, _, _, _) :-
    var(Positions), !.
valid_arguments([], Arity, Arity, _, _, _).
valid_arguments([Position|Positions], I0, Arity, Term, From, To) :-
    I0 < Arity,
    I is I0+1,
    arg(I, Term, X),
    valid(Position, X, From, To),
    valid_arguments(Positions, I, Arity, Term, From, To).

/* The order of the pairs in the text is not that of the dict. */
position_keys([], []).
position_keys([Position|Positions], [Key-Position|Keyed]) :-
    nonvar(Position),
    Position = key_value_position(_, _, _, _, Key, _, _),
    nonvar(Key),
    position_keys(Positions, Keyed).

valid_pairs([], [], _, _).
valid_pairs([Key-Position|Keyed], [Key0-Value|Pairs], Min, Max) :-
    Key == Key0,
    Position = key_value_position(From, To, ColonFrom, ColonTo, _, KeyPosition, ValuePosition),
    within(From, To, Min, Max),
    within(ColonFrom, ColonTo, From, To),
    valid(KeyPosition, Key, From, To),
    valid(ValuePosition, Value, From, To),
    valid_pairs(Keyed, Pairs, Min, Max).
