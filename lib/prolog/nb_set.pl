:- module(nb_set, [empty_nb_set/1, add_nb_set/2, add_nb_set/3]).

% The path stores the low bits already consumed from the hash. Use the
% remaining bits to select a bucket, then compare actual keys for variants.
empty_nb_set(set(empty)).
add_nb_set(Key, Set) :- add_nb_set(Key, Set, _).
add_nb_set(Key, Set, New) :-
    variant_hash(Key, Hash),
    insert(Set, 1, Hash, Key, New).

insert(Parent, Slot, Hash, Key, New) :-
    arg(Slot, Parent, Child),
    ( Child == empty ->
        New = true,
        nb_setarg(Slot, Parent, bucket(Hash, [Key], empty, empty))
    ; Child = bucket(H, Keys, _, _),
      ( Hash =:= H ->
          ( contains(Keys, Key) -> New = false
          ; New = true, nb_setarg(2, Child, [Key|Keys]) )
      ; Next is 3 + Hash mod 2, Rest is Hash // 2,
        insert(Child, Next, Rest, Key, New) ) ).

contains([X|_], K) :- X =@= K, !.
contains([_|Xs], K) :- contains(Xs, K).
