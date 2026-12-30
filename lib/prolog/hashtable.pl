/* Hash tables that change in place, and change back on backtracking. A table
 * is ht(Count, Size, Buckets), where each of the Size buckets is a list of
 * Key-Value. Two keys are the same if they are identical, so a key must not
 * be bound further while it is in a table. A clause that changes a term shows
 * its functor. From that the system knows which terms can change. */
:- module(hashtable, [ht_new/1, ht_is_hashtable/1, ht_size/2, ht_put/3, ht_put_new/3, ht_put/5,
                      ht_update/4, ht_get/3, ht_del/3, ht_gen/3, ht_keys/2, ht_pairs/2]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(pairs)).

ht_new(ht(0, 0, buckets)).

ht_is_hashtable(HT) :-
    nonvar(HT), HT = ht(Count, Size, Buckets),
    integer(Count), integer(Size), Count >= 0,
    ( Size =:= 0 -> Buckets == buckets ; compound(Buckets), functor(Buckets, buckets, Size) ).

ht_size(ht(Count, _, _), Count).

table(HT, Count, Size, Buckets) :-
    ( var(HT) -> instantiation_error(HT) ; HT = ht(Count, Size, Buckets) ).

/* found(+HT, +Key, -Entry): the pair of the table itself. */
found(HT, Key, Entry) :-
    table(HT, _, Size, Buckets), Size > 0,
    place(Key, Size, I), arg(I, Buckets, Bucket), same_key(Bucket, Key, Entry).

same_key([Entry0|Rest], Key, Entry) :-
    Entry0 = Key0-_,
    ( Key0 == Key -> Entry = Entry0 ; same_key(Rest, Key, Entry) ).

/* A key with variables is found by what does not depend on them. */
place(Key, Size, I) :-
    term_hash(Key, Hash0),
    ( var(Hash0) -> functor(Key, Name, Arity), term_hash(Name/Arity, Hash) ; Hash = Hash0 ),
    I is Hash mod Size+1.

ht_get(HT, Key, Value) :- found(HT, Key, _-Found), Value = Found.

/* Whatever changes a table first asks for the key. */
known(Key) :- ( var(Key) -> instantiation_error(Key) ; true ).

ht_put(HT, Key, Value) :-
    known(Key),
    (   found(HT, Key, Entry) -> Entry = _-_, setarg(2, Entry, Value) ; add(HT, Key, Value)   ).

ht_put_new(HT, Key, Value) :- known(Key), \+ found(HT, Key, _), add(HT, Key, Value).

ht_update(HT, Key, Old, New) :-
    known(Key), found(HT, Key, Entry), Entry = _-Old, setarg(2, Entry, New).

ht_put(HT, Key, Value, IfNew, Old) :-
    known(Key),
    (   found(HT, Key, Entry) -> Entry = _-Old, setarg(2, Entry, Value)
    ;   Old = IfNew, add(HT, Key, Value)
    ).

add(HT, Key, Value) :-
    table(HT, Count, Size0, _),
    ( Count < 2*Size0 -> true ; most_buckets(Size0) -> true ; grow(HT, Size0) ),
    HT = ht(_, Size, Buckets),
    place(Key, Size, I), arg(I, Buckets, Bucket),
    functor(Buckets, buckets, _), setarg(I, Buckets, [Key-Value|Bucket]),
    Count1 is Count+1, setarg(1, HT, Count1).

/* A term has room for no more. From then on the buckets grow longer. */
most_buckets(32768).

grow(HT, Size0) :-
    HT = ht(_, _, Buckets0), Size is max(8, 4*Size0),
    functor(Buckets, buckets, Size), empty(Size, Buckets),
    move(Size0, Buckets0, Size, Buckets),
    setarg(2, HT, Size), setarg(3, HT, Buckets).

empty(I, Buckets) :-
    ( I =:= 0 -> true ; arg(I, Buckets, []), I1 is I-1, empty(I1, Buckets) ).

move(I, From, Size, To) :-
    ( I =:= 0 -> true
    ; arg(I, From, Bucket), move_entries(Bucket, Size, To), I1 is I-1, move(I1, From, Size, To) ).
move_entries([], _, _).
move_entries([Entry|Entries], Size, Buckets) :-
    Entry = Key-_, place(Key, Size, I), arg(I, Buckets, Bucket),
    functor(Buckets, buckets, _), setarg(I, Buckets, [Entry|Bucket]),
    move_entries(Entries, Size, Buckets).

ht_del(HT, Key, Value) :-
    known(Key), found(HT, Key, Entry), Entry = _-Value,
    HT = ht(Count, Size, Buckets),
    place(Key, Size, I), arg(I, Buckets, Bucket0),
    without(Bucket0, Key, Bucket),
    functor(Buckets, buckets, _), setarg(I, Buckets, Bucket),
    Count1 is Count-1, setarg(1, HT, Count1).
without([Entry|Rest], Key, Bucket) :-
    Entry = Key0-_,
    ( Key0 == Key -> Bucket = Rest ; Bucket = [Entry|Bucket1], without(Rest, Key, Bucket1) ).

/* Backtracking does not see the changes made since the call. */
ht_gen(HT, Key, Value) :-
    (   ground(Key) -> ht_get(HT, Key, Value)
    ;   entries(HT, Entries), member(Key-Value, Entries)
    ).

/* The entries are new pairs, which later changes leave alone. */
entries(HT, Entries) :- table(HT, _, Size, Buckets), entries(Size, Buckets, [], Entries).
entries(I, Buckets, Entries0, Entries) :-
    ( I =:= 0 -> Entries = Entries0
    ; arg(I, Buckets, Bucket), listed(Bucket, Entries0, Entries1),
      I1 is I-1, entries(I1, Buckets, Entries1, Entries) ).
listed([], Entries, Entries).
listed([Key-Value|Rest], Entries0, [Key-Value|Entries]) :- listed(Rest, Entries0, Entries).

/* In the standard order of the keys. */
ht_keys(HT, Keys) :- entries(HT, Entries), pairs_keys(Entries, Keys0), sort(Keys0, Keys).
ht_pairs(HT, Pairs) :-
    (   ht_is_hashtable(HT) -> entries(HT, Entries), sort(1, @<, Entries, Sorted), Pairs = Sorted
    ;   must_be(list(pair), Pairs), ht_new(HT0), put_pairs(Pairs, HT0), HT = HT0
    ).
put_pairs([], _).
put_pairs([Key-Value|Pairs], HT) :- ht_put(HT, Key, Value), put_pairs(Pairs, HT).
