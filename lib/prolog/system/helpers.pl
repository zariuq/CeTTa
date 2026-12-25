/* What libraries written for SWI-Prolog call for speed. */
:- module(system_helpers, ['$is_char'/1, '$is_char_code'/1, '$is_char_list'/2, '$is_code_list'/2,
                           '$seek_list'/4, '$filled_array'/4, '$term_size'/3, '$get_dict_ex'/3,
                           '$btree_avl_put'/4]).
:- autoload(library(assoc)).

'$is_char'(X) :- atom(X), atom_length(X, 1).

'$is_char_code'(X) :- integer(X), X >= 0, X =< 0x10ffff.

% '$is_char_list'(+List, ?Length), '$is_code_list'(+List, ?Length): they fail for
% a list that is not finished, or not known to consist of these.
'$is_char_list'(List, Length) :- is_list(List), characters(List), length(List, N), Length = N.
'$is_code_list'(List, Length) :- is_list(List), codes(List), length(List, N), Length = N.

characters([]).
characters([X|Xs]) :- '$is_char'(X), characters(Xs).
codes([]).
codes([X|Xs]) :- '$is_char_code'(X), codes(Xs).

% '$seek_list'(+Count, +List, -Left, -Tail): Tail is List without its first Count
% elements; if it ends before, Left is how many more there should have been.
'$seek_list'(Count, List, Left, Tail) :-
    whole(Count, '$seek_list'/4),
    skip(Count, List, Left0, Tail0),
    Left = Left0, Tail = Tail0.

skip(Count, List, Left, Tail) :-
    (   Count > 0, nonvar(List), List = [_|Rest]
    ->  Count1 is Count-1, skip(Count1, Rest, Left, Tail)
    ;   Left = Count, Tail = List
    ).

% '$filled_array'(?Array, +Name, +Arity, ?Value): every argument of Array is Value.
'$filled_array'(Array, Name, Arity, Value) :-
    (   var(Name) -> fails(instantiation_error, '$filled_array'/4)
    ;   atom(Name) -> true
    ;   fails(type_error(atom, Name), '$filled_array'/4)
    ),
    natural(Arity, '$filled_array'/4),
    compound_name_arity(Filled, Name, Arity),
    fill(Arity, Filled, Value),
    Array = Filled.

fill(0, _, _) :- !.
fill(I, Filled, Value) :- arg(I, Filled, Value), I1 is I-1, fill(I1, Filled, Value).

% '$term_size'(+Term, ?Most, -Size): fails if Term is larger than Most.
'$term_size'(Term, Most, Size) :-
    (   var(Most) -> term_size(Term, Size)
    ;   natural(Most, '$term_size'/3), term_size(Term, Size0), Size0 =< Most, Size = Size0
    ).

% '$get_dict_ex'(?Key, +Dict, ?Value): a key that Dict does not have is an error.
'$get_dict_ex'(Key, Dict, Value) :-
    is_dict(Dict),
    (   var(Key) -> get_dict(Key, Dict, Value)
    ;   is_key(Key),
        (   get_dict(Key, Dict, Value0) -> Value = Value0
        ;   fails(existence_error(key, Key, Dict), '$get_dict_ex'/3)
        )
    ).

is_key(Key) :- atom(Key), !.
is_key([]) :- !.
is_key(Key) :- integer(Key), current_prolog_flag(max_tagged_integer, Max), abs(Key) =< Max.

/* '$btree_avl_put'(+Key, +Tree, +Value, -New): put_assoc/4. What is no tree on
 * the way to the place of Key makes it fail. */
'$btree_avl_put'(Key, Tree, Value, New) :- way(Tree, Key), put_assoc(Key, Tree, Value, New0), New = New0.

way(Tree, _) :- Tree == t, !.
way(Tree, Key) :-
    nonvar(Tree), Tree = t(Key0, _, Lean, Left, Right),
    compare(Order, Key, Key0),
    (   Order = (=) -> true
    ;   Lean == (-) -> true
    ;   Lean == (<) -> Left \== t
    ;   Lean == (>), Right \== t
    ),
    (   Order = (=) -> true
    ;   Order = (<) -> way(Left, Key)
    ;   way(Right, Key)
    ).

whole(X, PI) :-
    ( integer(X) -> true ; var(X) -> fails(instantiation_error, PI) ; fails(type_error(integer, X), PI) ).
natural(X, PI) :- whole(X, PI), ( X >= 0 -> true ; fails(domain_error(not_less_than_zero, X), PI) ).

fails(Error, PI) :- throw(error(Error, context(system:PI, _))).
