:- module(system_dicts, [
    is_dict/1, is_dict/2, dict_pairs/3, dict_create/3,
    get_dict/3, get_dict/5, put_dict/3, put_dict/4, del_dict/4,
    select_dict/3, (:<)/2, (>:<)/2, dict_same_keys/2,
    b_set_dict/3, nb_set_dict/3, nb_link_dict/3, ('.')/3
]).
:- autoload(library(error)).

/* A dict is a compound whose functor belongs to dicts alone. Its first
 * argument is the tag. Then each value comes before its key, in the standard
 * order of the keys, which are atoms and small integers. */
is_dict(Term) :-
    compound(Term), arg(1, Term, _), functor(Term, 'C\'dict\'', Arity), Arity /\ 1 =:= 1.
is_dict(Term, Tag) :- is_dict(Term), arg(1, Term, Tag).

/* The tag of a dict, and the list of its values and keys. */
parts(Dict, Tag, Parts) :- Dict =.. [_, Tag|Parts].
dict(Tag, Parts, Dict) :- Dict =.. ['C\'dict\'', Tag|Parts].

key(Key) :- var(Key), !, instantiation_error(Key).
key(Key) :- atom(Key), !.
key([]) :- !.
key(Key) :- integer(Key), Key >= -36028797018963968, Key =< 36028797018963967, !.
key(Key) :- type_error('dict-key', Key).

must_be_dict(Term) :- is_dict(Term), !.
must_be_dict(Term) :- var(Term), !, instantiation_error(Term).
must_be_dict(Term) :- type_error(dict, Term).

/* The argument with the value of a key. */
place(Dict, Key, Place) :-
    functor(Dict, _, Arity), Last is Arity//2, place(1, Last, Key, Dict, Place).
place(First, Last, Key, Dict, Place) :-
    First =< Last,
    Middle is (First+Last)//2, K is 2*Middle+1, arg(K, Dict, Found),
    compare(Order, Key, Found),
    place(Order, First, Middle, Last, Key, Dict, Place).
place(=, _, Middle, _, _, _, Place) :- Place is 2*Middle.
place(<, First, Middle, _, Key, Dict, Place) :-
    Last is Middle-1, place(First, Last, Key, Dict, Place).
place(>, _, Middle, Last, Key, Dict, Place) :-
    First is Middle+1, place(First, Last, Key, Dict, Place).

/* A dict, or the list of its keys and values, each Key=Value, Key-Value,
 * Key:Value or Key(Value). */
data(Data, Dict) :- is_dict(Data), !, Dict = Data.
data(Data, Dict) :- listed(Data, 'key-value', Parts), dict(_, Parts, Dict).

listed(Data, Kind, Parts) :-
    (   is_list(Data) -> true
    ;   var(Data) -> instantiation_error(Data)
    ;   Data = [_|_] -> type_error(list, Data)
    ;   type_error('dict-data', Data)
    ),
    pairs(Data, Kind, Pairs), keysort(Pairs, Sorted), sorted_parts(Sorted, Parts).

pairs([], _, []).
pairs([Item|Items], Kind, [Key-Value|Pairs]) :-
    (   var(Item) -> instantiation_error(Item)
    ;   pair(Item, Kind, Key, Value) -> key(Key)
    ;   type_error(Kind, Item)
    ),
    pairs(Items, Kind, Pairs).

pair(Key-Value, _, Key, Value).
pair(Key=Value, 'key-value', Key, Value).
pair(Key:Value, 'key-value', Key, Value).
pair(Item, 'key-value', Key, Value) :- compound(Item), arg(1, Item, Value), functor(Item, Key, 1).

sorted_parts([], []).
sorted_parts([Key-Value|Pairs], [Value, Key|Parts]) :-
    ( Pairs = [Next-_|_], Next == Key -> throw(error(duplicate_key(Key), _)) ; true ),
    sorted_parts(Pairs, Parts).

/* dict_pairs(?Dict, ?Tag, ?Pairs), where Pairs is a list of Key-Value. */
dict_pairs(Data, Tag, Pairs) :- nonvar(Data), !,
    data(Data, Dict), parts(Dict, Tag, Parts), parts_pairs(Parts, Pairs).
dict_pairs(Dict, _, Pairs) :- is_dict(Pairs), !, Dict = Pairs.
dict_pairs(Dict, Tag, Pairs) :- listed(Pairs, pair, Parts), dict(Tag, Parts, Dict).

parts_pairs([], []).
parts_pairs([Value, Key|Parts], [Key-Value|Pairs]) :- parts_pairs(Parts, Pairs).

dict_create(Dict, _, Data) :- is_dict(Data), !, Dict = Data.
dict_create(Dict, Tag, Data) :- listed(Data, 'key-value', Parts), dict(Tag, Parts, Dict).

get_dict(Key, Dict, Value) :-
    must_be_dict(Dict),
    (   var(Key) -> functor(Dict, _, Arity), entry(3, Arity, Dict, Key, Value)
    ;   key(Key), place(Dict, Key, Place), arg(Place, Dict, Value)
    ).

entry(K, Arity, Dict, Key, Value) :- K >= Arity, !, K =:= Arity, entry(K, Dict, Key, Value).
entry(K, _, Dict, Key, Value) :- entry(K, Dict, Key, Value).
entry(K, Arity, Dict, Key, Value) :- Next is K+2, entry(Next, Arity, Dict, Key, Value).
entry(K, Dict, Key, Value) :- V is K-1, arg(V, Dict, Value), arg(K, Dict, Key).

/* New is the dict with NewValue in place of the value of a key. */
get_dict(Key, Data, Value, New, NewValue) :-
    data(Data, Dict), key(Key), parts(Dict, Tag, Parts),
    removed(Parts, Key, Value, Others), put(Others, Key, NewValue, NewParts),
    dict(Tag, NewParts, New).

put_dict(Key, Data, Value, New) :-
    data(Data, Dict), key(Key), parts(Dict, Tag, Parts),
    put(Parts, Key, Value, NewParts), dict(Tag, NewParts, New).

put([], Key, Value, [Value, Key]).
put([Old, K|Parts], Key, Value, New) :-
    compare(Order, Key, K), put(Order, Key, Value, Old, K, Parts, New).
put(<, Key, Value, Old, K, Parts, [Value, Key, Old, K|Parts]).
put(=, Key, Value, _, _, Parts, [Value, Key|Parts]).
put(>, Key, Value, Old, K, Parts, [Old, K|New]) :- put(Parts, Key, Value, New).

/* All of New, and what else the dict has. */
put_dict(New, Data, Dict) :-
    data(Data, Old), data(New, NewDict),
    parts(NewDict, _, NewParts), parts(Old, Tag, OldParts),
    merged(NewParts, OldParts, Parts), dict(Tag, Parts, Dict).

merged([], Parts, Parts).
merged([Value, Key|New], Old, Parts) :- merged(Old, Value, Key, New, Parts).
merged([], Value, Key, New, [Value, Key|New]).
merged([V, K|Old], Value, Key, New, Parts) :-
    compare(Order, Key, K), merged(Order, Value, Key, New, V, K, Old, Parts).
merged(<, Value, Key, New, V, K, Old, [Value, Key|Parts]) :- merged(New, [V, K|Old], Parts).
merged(=, Value, Key, New, _, _, Old, [Value, Key|Parts]) :- merged(New, Old, Parts).
merged(>, Value, Key, New, V, K, Old, [V, K|Parts]) :- merged(Old, Value, Key, New, Parts).

del_dict(Key, Data, Value, New) :-
    data(Data, Dict), key(Key), parts(Dict, Tag, Parts),
    removed(Parts, Key, Value, Others), dict(Tag, Others, New).

removed([V, K|Parts], Key, Value, Others) :-
    compare(Order, Key, K), removed(Order, Key, Value, V, K, Parts, Others).
removed(=, _, Value, Value, _, Parts, Parts).
removed(>, Key, Value, V, K, Parts, [V, K|Others]) :- removed(Parts, Key, Value, Others).

/* The tag # goes with any other one. */
matching(DataA, DataB, A, B) :-
    data(DataA, DictA), data(DataB, DictB), parts(DictA, TagA, A), parts(DictB, TagB, B),
    ( ( TagA == # ; TagB == # ) -> true ; TagA = TagB ).

/* Every key of Select has the same value in From, which Rest does not hold. */
select_dict(Select, From, Rest) :- selected(Select, From, Others), dict(#, Others, Rest).
Select :< From :- selected(Select, From, _).

selected(Select, From, Others) :-
    matching(Select, From, A, B), select_all(A, B, Others).
select_all([], Others, Others).
select_all([Value, Key|Select], From, Others) :-
    removed(From, Key, Value, Rest, Others, Tail), select_all(Select, Rest, Tail).

/* The parts before a key and those behind it. */
removed([V, K|Parts], Key, Value, Rest, Before, Tail) :-
    compare(Order, Key, K), removed(Order, Key, Value, V, K, Parts, Rest, Before, Tail).
removed(=, _, Value, Value, _, Rest, Rest, Tail, Tail).
removed(>, Key, Value, V, K, Parts, Rest, [V, K|Before], Tail) :-
    removed(Parts, Key, Value, Rest, Before, Tail).

/* The dicts have the same values for the keys that they share. */
A >:< B :- matching(A, B, PartsA, PartsB), agree(PartsA, PartsB).
agree([], _).
agree([Value, Key|A], B) :- agree(B, Value, Key, A).
agree([], _, _, _).
agree([V, K|B], Value, Key, A) :- compare(Order, Key, K), agree(Order, Value, Key, A, V, K, B).
agree(<, _, _, A, V, K, B) :- agree(A, [V, K|B]).
agree(=, Value, _, A, Value, _, B) :- agree(A, B).
agree(>, Value, Key, A, _, _, B) :- agree(B, Value, Key, A).

dict_same_keys(A, B) :- var(A), is_dict(B), !, same_keys(B, A).
dict_same_keys(A, B) :- must_be_dict(A), same_keys(A, B).
same_keys(Dict, Other) :- var(Other), !,
    parts(Dict, _, Parts), other_values(Parts, New), dict(_, New, Other).
same_keys(Dict, Other) :-
    must_be_dict(Other), parts(Dict, _, A), parts(Other, _, B), equal_keys(A, B).

other_values([], []).
other_values([_, Key|Parts], [_, Key|New]) :- other_values(Parts, New).
equal_keys([], []).
equal_keys([_, Key|A], [_, K|B]) :- Key == K, equal_keys(A, B).

/* Assignment to the value of a key that the dict has. Each clause shows the
 * functor, so that only dicts are terms that can change. */
b_set_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), setarg(Place, Dict, Value).
nb_set_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), nb_setarg(Place, Dict, Value).
nb_link_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), nb_linkarg(Place, Dict, Value).

present(Key, Dict, Place) :-
    must_be_dict(Dict), key(Key),
    ( place(Dict, Key, Found) -> Place = Found ; existence_error(key, Key, Dict) ).

/* Data.Function: the value of a key, a function that every dict has, or one
 * that the module with the name of the tag defines. */
'.'(Data, Function, Value) :-
    (   is_dict(Data) -> Dict = Data
    ;   is_list(Data) -> data(Data, Dict)
    ;   must_be_dict(Data)
    ),
    evaluated(Function, Dict, Value).

evaluated(Key, Dict, Value) :- var(Key), !, get_dict(Key, Dict, Value).
evaluated(get(Path), Dict, Value) :- !, within(Path, Dict, Value).
evaluated(get(Path, Default), Dict, Value) :- !,
    ( within(Path, Dict, Found) *-> Value = Found ; Value = Default ).
evaluated(put(New), Dict, Value) :- !, put_dict(New, Dict, Value).
evaluated(put(Path, New), Dict, Value) :- !, path(Path, [], Keys), store(Keys, Dict, New, Value).
evaluated(Function, Dict, Value) :- compound(Function), !,
    arg(1, Dict, Tag), call(Tag:Function, Dict, Value).
evaluated(Key, Dict, Value) :- ( atom(Key) ; integer(Key) ; Key == [] ), !,
    ( get_dict(Key, Dict, Found) -> Value = Found ; existence_error(key, Key, Dict) ).
evaluated(Function, _, _) :- type_error(callable, Function).

/* A path Key/Key/... leads into the dicts within a dict. */
within(Path, Dict, Value) :- nonvar(Path), Path = Front/Key, !,
    within(Front, Dict, Inner), get_dict(Key, Inner, Value).
within(Key, Dict, Value) :- get_dict(Key, Dict, Value).

path(Path, Keys, All) :- nonvar(Path), Path = Front/Key, !, key(Key), path(Front, [Key|Keys], All).
path(Key, Keys, [Key|Keys]) :- key(Key).

store([Key], Dict, Value, New) :- !, put_dict(Key, Dict, Value, New).
store([Key|Keys], Dict, Value, New) :-
    ( get_dict(Key, Dict, Found), is_dict(Found) -> Inner = Found ; dict(#, [], Inner) ),
    store(Keys, Inner, Value, NewInner), put_dict(Key, Dict, NewInner, New).
