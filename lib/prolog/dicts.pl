:- module(dicts, [
    mapdict/2, mapdict/3, mapdict/4, dict_keys/2, dict_size/2, dict_fill/4, dict_no_fill/3,
    dicts_same_tag/2, dicts_same_keys/2, dicts_to_same_keys/3, dicts_slice/3,
    dicts_join/3, dicts_join/4, dicts_to_compounds/4
]).
:- autoload(library(error)).
:- autoload(library(pairs)).
:- autoload(library(ordsets)).
:- meta_predicate
    mapdict(2, +), mapdict(3, ?, ?), mapdict(4, ?, ?, ?),
    dicts_to_same_keys(+, 3, -), dicts_to_compounds(?, +, 3, ?).

/* Call Goal with every key and its value in each of the dicts. One that is
 * unbound becomes a dict with the same keys. */
mapdict(Goal, Dict) :- must_be(dict, Dict), dict_pairs(Dict, _, Pairs), map(Pairs, Goal).
mapdict(Goal, A, B) :-
    same_keys(A, B),
    dict_pairs(A, _, PairsA), dict_pairs(B, _, PairsB), map(PairsA, PairsB, Goal).
mapdict(Goal, A, B, C) :-
    ( var(A), var(B) -> same_keys(C, A) ; true ), same_keys(A, B), same_keys(B, C),
    dict_pairs(A, _, PairsA), dict_pairs(B, _, PairsB), dict_pairs(C, _, PairsC),
    map(PairsA, PairsB, PairsC, Goal).

same_keys(A, B) :- ( dict_same_keys(A, B) -> true ; domain_error(incompatible_dict, B) ).

map([], _).
map([Key-Value|Pairs], Goal) :- call(Goal, Key, Value), map(Pairs, Goal).
map([], [], _).
map([Key-A|As], [_-B|Bs], Goal) :- call(Goal, Key, A, B), map(As, Bs, Goal).
map([], [], [], _).
map([Key-A|As], [_-B|Bs], [_-C|Cs], Goal) :- call(Goal, Key, A, B, C), map(As, Bs, Cs, Goal).

dict_keys(Dict, Keys) :- dict_pairs(Dict, _, Pairs), pairs_keys(Pairs, Keys).
dict_size(Dict, Size) :- must_be(dict, Dict), functor(Dict, _, Arity), Size is Arity//2.

/* What dicts_to_same_keys/3 can put where a dict lacks a key. */
dict_fill(Value, _, _, Copy) :- copy_term(Value, Copy).
dict_no_fill(Key, Dict, Dict.Key).

dicts_same_tag([], _).
dicts_same_tag([Dict|Dicts], Tag) :- is_dict(Dict, Tag), dicts_same_tag(Dicts, Tag).

dicts_same_keys([], _).
dicts_same_keys([Dict|Dicts], Keys) :- dict_keys(Dict, Keys), dicts_same_keys(Dicts, Keys).

/* Give every dict the keys of all, with the value call(OnEmpty, Key, Dict, Value)
 * for one that it lacks. A list with an unbound end stops there. */
dicts_to_same_keys(Dicts, OnEmpty, Filled) :-
    once(all_keys(Dicts, [], Keys)), fill_all(Dicts, Keys, OnEmpty, Filled).
all_keys([], Keys, Keys).
all_keys([Dict|Dicts], Keys0, Keys) :-
    dict_keys(Dict, New), ord_union(Keys0, New, Keys1), all_keys(Dicts, Keys1, Keys).
fill_all([], _, _, []).
fill_all([Dict|Dicts], Keys, OnEmpty, [New|Filled]) :-
    values(Keys, Dict, OnEmpty, Values), pairs_keys_values(Pairs, Keys, Values),
    dict_pairs(Dict, Tag, _), dict_pairs(New, Tag, Pairs),
    fill_all(Dicts, Keys, OnEmpty, Filled).
values([], _, _, []).
values([Key|Keys], Dict, OnEmpty, [Value|Values]) :-
    ( get_dict(Key, Dict, Found) -> Value = Found ; call(OnEmpty, Key, Dict, Value) ),
    values(Keys, Dict, OnEmpty, Values).

/* Only the values of Keys. */
dicts_slice(Keys, Dicts, Slices) :- sort(Keys, Set), slices(Dicts, Set, Slices).
slices([], _, []).
slices([Dict|Dicts], Keys, [Slice|Slices]) :-
    dict_pairs(Dict, Tag, Pairs), chosen(Pairs, Keys, Chosen), dict_pairs(Slice, Tag, Chosen),
    slices(Dicts, Keys, Slices).
chosen([], _, []).
chosen([Key-Value|Pairs], Keys, Chosen) :-
    ( ord_memberchk(Key, Keys) -> Chosen = [Key-Value|Rest] ; Chosen = Rest ),
    chosen(Pairs, Keys, Rest).

/* Unite the dicts with the same value for Key, which agree on their other
 * common keys. The result is in the order of these values. */
dicts_join(Key, Dicts, Joined) :-
    (   valued(Dicts, Key, Pairs0) -> keysort(Pairs0, Pairs), join(Pairs, Joined)
    ;   sort(Key, @=<, Dicts, Sorted), ( Sorted == [] -> Joined = [] ; Joined = [_|_], all_have(Sorted, Key) )
    ).
join([], []).
join([Value-A, Other-B|Pairs], Joined) :- Value == Other, !, unite(A, B, C), join([Value-C|Pairs], Joined).
join([_-Dict|Pairs], [Dict|Joined]) :- join(Pairs, Joined).

/* The same for two lists of which each has a value once. */
dicts_join(Key, DictsA, DictsB, Joined) :-
    (   valued(DictsA, Key, A0), valued(DictsB, Key, B0)
    ->  keysort(A0, A), keysort(B0, B), join(A, B, Joined)
    ;   sort(Key, @=<, DictsA, A), sort(Key, @=<, DictsB, B), all_have(A, Key), all_have(B, Key), Joined = []
    ).
join([], Pairs, Dicts) :- !, pairs_values(Pairs, Dicts).
join(Pairs, [], Dicts) :- !, pairs_values(Pairs, Dicts).
join([KeyA-A|As], [KeyB-B|Bs], [Dict|Joined]) :-
    compare(Order, KeyA, KeyB),
    (   Order == (=) -> unite(A, B, Dict), join(As, Bs, Joined)
    ;   Order == (<) -> Dict = A, join(As, [KeyB-B|Bs], Joined)
    ;   Dict = B, join([KeyA-A|As], Bs, Joined)
    ).
unite(A, B, C) :- A >:< B, put_dict(A, B, C).

/* valued(+Dicts, +Key, -Pairs) fails if another kind of key or term is in the
 * way. Then sort/4 tells what is wrong, or the first term without the key. */
valued(Dicts, Key, Pairs) :-
    ( atom(Key) -> true ; integer(Key) -> true ; Key == [] ), is_list(Dicts), values_of(Dicts, Key, Pairs).
values_of([], _, []).
values_of([Dict|Dicts], Key, [Value-Dict|Pairs]) :-
    is_dict(Dict), get_dict(Key, Dict, Value), !, values_of(Dicts, Key, Pairs).
all_have([], _).
all_have([Dict|Dicts], Key) :-
    ( get_dict(Key, Dict, _) -> true ; existence_error(key, Key, Dict) ), all_have(Dicts, Key).

/* A compound has the values of Keys as arguments and the tag as name, which
 * is row if the dict has none. */
dicts_to_compounds([], _, _, []).
dicts_to_compounds([Dict|Dicts], Keys, OnEmpty, [Compound|Compounds]) :-
    (   is_dict(Dict, Tag)
    ->  values(Keys, Dict, OnEmpty, Values), ( atom(Tag) -> Name = Tag ; Name = row ),
        compound_name_arguments(Compound, Name, Values)
    ;   compound(Compound), compound_name_arguments(Compound, Tag, Values),
        pairs_keys_values(Pairs, Keys, Values), dict_pairs(Dict, Tag, Pairs)
    ),
    dicts_to_compounds(Dicts, Keys, OnEmpty, Compounds).
