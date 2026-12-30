:- module(nb_set, [empty_nb_set/1, add_nb_set/2, add_nb_set/3, gen_nb_set/2,
                   size_nb_set/2, nb_set_to_list/2]).
:- autoload(library(error), [instantiation_error/1]).
:- autoload(library(lists), [append/3, member/2]).

% A set holds a tree of buckets and the number of its keys. The path stores
% the low bits already consumed from the hash. Use the remaining bits to
% select a bucket, then compare actual keys for variants.
empty_nb_set(set(empty, 0)).
add_nb_set(Key, Set) :- add_nb_set(Key, Set, _).
add_nb_set(Key, Set, New) :-
    ( var(Set) -> instantiation_error(Set) ; Set = set(_, _) ),
    variant_hash(Key, Hash),
    insert(Set, 1, Hash, Key, New),
    ( New == true -> count(Set) ; true ).

insert(Parent, Slot, Hash, Key, New) :-
    arg(Slot, Parent, Child),
    ( Child == empty ->
        New = true,
        fill(Parent, Slot, bucket(Hash, [Key], empty, empty))
    ; Child = bucket(H, Keys, _, _),
      ( Hash =:= H ->
          ( contains(Keys, Key) -> New = false
          ; New = true, nb_setarg(2, Child, [Key|Keys]) )
      ; Next is 3 + Hash mod 2, Rest is Hash // 2,
        insert(Child, Next, Rest, Key, New) ) ).

% The two constructors whose arguments change.
fill(Set, Slot, Child) :- Set = set(_, _), !, nb_setarg(Slot, Set, Child).
fill(Parent, Slot, Child) :- Parent = bucket(_, _, _, _), nb_setarg(Slot, Parent, Child).
count(Set) :- Set = set(_, N), N1 is N + 1, nb_setarg(2, Set, N1).

contains([X|_], K) :- X =@= K, !.
contains([_|Xs], K) :- contains(Xs, K).

% Both give the keys in the standard order.
gen_nb_set(set(Tree, _), Key) => nb_set_to_list(set(Tree, _), Keys), member(Key, Keys).
nb_set_to_list(set(Tree, _), List) => keys(Tree, [], Keys), sort(Keys, List).

size_nb_set(set(_, Count), Size) => Size = Count.
keys(empty, Keys, Keys).
keys(bucket(_, Here, Left, Right), Keys0, Keys) :-
    append(Here, Keys0, Keys1),
    keys(Left, Keys1, Keys2),
    keys(Right, Keys2, Keys).
