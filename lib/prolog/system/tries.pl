:- module(system_tries, [
    trie_new/1, trie_destroy/1, is_trie/1, current_trie/1,
    trie_insert/2, trie_insert/3, trie_insert/4, trie_update/3, trie_delete/3, trie_lookup/3,
    trie_gen/2, trie_gen/3, trie_gen_compiled/2, trie_gen_compiled/3, trie_term/2, trie_property/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).

/* A trie is a table from terms to values, in which two keys are the same one if
 * they differ only in the names of their variables. A program has a handle for it.
 * Each entry is a clause of a predicate that this trie alone has:
 *     Predicate(Hash, Key, KeyGoals, Value, ValueGoals)
 * The goals put the attributes back on the variables of a term. The first
 * entry decides whether the keys have values, and so the kind of the trie. */
:- dynamic trie/2, kind/2, attributed/1, cyclic/2, unused/1.
/* As in SWI-Prolog a trie is no part of the database that a transaction can undo. */
:- '$notransact'((trie/2, kind/2, attributed/1, cyclic/2, unused/1)).

/* A new trie takes the predicate of one that nothing refers to any more. */
trie_new(Trie) :-
    '$new_handle'(trie, New, Id),
    '$lost_handles'(trie, Lost), maplist(discard, Lost),
    ( retract(unused(Name)) -> true
    ; atom_concat('$trie_', Id, Name), dynamic(system_tries:Name/5), '$notransact'(system_tries:Name/5) ),
    assertz(trie(Id, Name)),
    Trie = New.

trie_destroy(Trie) :- predicate(Trie, _, Id), '$forget_handle'(Trie), discard(Id).

discard(Id) :-
    retract(trie(Id, Name)), !,
    entry(Name, _, _, _, _, _, Entry), retractall(Entry),
    retractall(kind(Id, _)), retractall(attributed(Id)), retractall(cyclic(Id, _)),
    assertz(unused(Name)).
discard(_).

is_trie(Trie) :- nonvar(Trie), current_trie(Trie), !.
current_trie(Trie) :- var(Trie), !,
    (   '$handles'(trie, Tries), member(Trie, Tries)
    ;   '$tables'(_, _, Tables), member(Place-_, Tables), '$handle'(Trie, table, Place)
    ).
current_trie(Trie) :- '$handle'(Trie, Family, Id), current(Family, Id).
current(trie, Id) :- trie(Id, _), !.
current(table, Id) :- '$tables'(_, _, Tables), memberchk(Id-_, Tables).
current(table_index, _).

/* A table is a trie to read. Its answers follow from its clauses. */
predicate(Trie, Name, Id) :- predicate(Trie, modify, Name, Id).
predicate(Trie, Use, Name, Id) :-
    ( '$handle'(Trie, trie, Id) -> ( trie(Id, Name) -> true ; existence_error(trie, Trie) )
    ; var(Trie) -> instantiation_error(Trie)
    ; system_tables:view(Trie) -> permission_error(Use, trie, Trie)
    ; type_error(trie, Trie) ).
entry(Name, Hash, Key, KeyGoals, Value, ValueGoals, Entry) :-
    Entry =.. [Name, Hash, Key, KeyGoals, Value, ValueGoals].

/* A term without attributes or cycles, and the goals that bring them back. */
plain(Term, Plain, Goals) :-
    ( acyclic_term(Term) -> Term1 = Term, Goals1 = []
    ; term_factorized(Term, Term1, Goals1) ),
    ( term_attvars(Term1-Goals1, []) -> Plain = Term1, Goals = Goals1
    ; copy_term(Term1-Goals1, Plain-Goals2, Goals3), append(Goals2, Goals3, Goals) ).

trie_insert(Trie, Key) :- insert(Trie, set, Key, 'C\'trienode\'', _).
trie_insert(Trie, Key, Value) :- insert(Trie, map, Key, Value, _).
trie_insert(Trie, Key, Value, Node) :- insert(Trie, map, Key, Value, Node).

/* The node of an entry is the reference of its clause. */
insert(Trie, Kind, Key, Value, Node) :-
    new_key(Trie, Kind, Key, Id, Name, Hash, Plain, Goals),
    (   known(Name, Hash, Plain, Goals, Old, OldGoals)
    ->  plain(Value, New, NewGoals),
        New-NewGoals \=@= Old-OldGoals, permission_error(modify, trie_key, Key)
    ;   add(Id, Name, Hash, Plain, Goals, Value, Node)
    ).

trie_update(Trie, Key, Value) :-
    new_key(Trie, map, Key, Id, Name, Hash, Plain, Goals),
    ( remove(Id, Name, Hash, Plain, Goals, _) -> true ; true ),
    add(Id, Name, Hash, Plain, Goals, Value, _).

new_key(Trie, Kind, Key, Id, Name, Hash, Plain, Goals) :-
    predicate(Trie, insert, Name, Id),
    ( kind(Id, Found) -> ( Found == Kind -> true ; permission_error(insert, trie, Trie) ) ; true ),
    ( acyclic_term(Key) -> true ; type_error(acyclic_term, Key) ),
    ( Found == Kind -> true ; assertz(kind(Id, Kind)) ),
    plain(Key, Plain, Goals), variant_hash(Plain-Goals, Hash).

/* The value of an entry has variables of its own. */
add(Id, Name, Hash, Plain, Goals, Value0, Node) :-
    ( Goals == [] -> true ; attributed(Id) -> true ; assertz(attributed(Id)) ),
    ( acyclic_term(Value0) -> true ; assertz(cyclic(Id, Hash)) ),
    plain(Value0, Value1, Goals1),
    ( ground(Value1) -> Value = Value1, ValueGoals = Goals1
    ; copy_term_nat(Value1-Goals1, Value-ValueGoals) ),
    entry(Name, Hash, Plain, Goals, Value, ValueGoals, Entry), assertz(Entry, Node).

known(Name, Hash, Plain, Goals, Value, ValueGoals) :-
    entry(Name, Hash, Key, KeyGoals, Value, ValueGoals, Entry),
    call(Entry), Key-KeyGoals =@= Plain-Goals, !.

/* Take the entry of a key away if its value unifies. */
remove(Id, Name, Hash, Plain, Goals, Value) :-
    entry(Name, Hash, Key, KeyGoals, Old, OldGoals, Entry),
    clause(Entry, true, Clause), Key-KeyGoals =@= Plain-Goals, !,
    maplist(call, OldGoals), Value = Old,
    erase(Clause), retractall(cyclic(Id, Hash)).

/* The place of a key, if it can be in the trie at all. */
place(Trie, Key, Id, Name, Hash, Plain, Goals) :-
    predicate(Trie, Name, Id), acyclic_term(Key), plain(Key, Plain, Goals), variant_hash(Plain-Goals, Hash).

trie_delete(Trie, Key, Value) :-
    place(Trie, Key, Id, Name, Hash, Plain, Goals), remove(Id, Name, Hash, Plain, Goals, Value).
trie_lookup(Trie, Key, Value) :-
    system_tables:view(Trie), !,
    system_tables:entry(Trie,Found,Entry), Found =@= Key, !, Value = Entry.
trie_lookup(Trie, Key, Value) :-
    place(Trie, Key, _, Name, Hash, Plain, Goals),
    known(Name, Hash, Plain, Goals, Found, FoundGoals),
    maplist(call, FoundGoals), Value = Found.

/* Every key that unifies with Key. */
trie_gen(Trie, Key) :- trie_gen(Trie, Key, _).
trie_gen(Trie, Key, Value) :-
    system_tables:view(Trie), !, system_tables:entry(Trie,Key,Value).
trie_gen(Trie, Key, Value) :-
    predicate(Trie, Name, Id),
    ( attributed(Id) -> ( Goals = [] ; Goals = [_|_] ) ; Goals = [] ),
    ( Goals == [] -> Key = Found ; true ),
    entry(Name, _, Found, Goals, Old, OldGoals, Entry), call(Entry),
    maplist(call, Goals), Key = Found,
    maplist(call, OldGoals), Value = Old.

/* The same. The clauses of the entries are compiled in any case. */
trie_gen_compiled(Trie, Key) :- trie_gen_compiled(Trie, Key, _).
trie_gen_compiled(Trie, Key, Value) :-
    system_tables:view(Trie), !, system_tables:entry(Trie,Key,Value).
trie_gen_compiled(Trie, Key, Value) :-
    ( nonvar(Trie), \+ '$handle'(Trie, trie, _) -> type_error(trie_or_clause, Trie)
    ; predicate(Trie, Name, Id) ),
    (   cyclic(Id, Hash), entry(Name, Hash, _, _, Old, Goals, Entry), call(Entry),
        maplist(call, Goals), cyclic_term(Old)
    ->  type_error(acyclic_term, Old)
    ;   true
    ),
    trie_gen(Trie, Key, Value).

trie_term(Node, Term) :-
    '$handle'(Node, node, _), !, system_tables:node_key(Node, Term).
trie_term(Node, Term) :-
    ( var(Node) -> instantiation_error(Node)
    ; is_address(Node), clause(system_tries:Entry, true, Node), entry(_, _, Plain, Goals, _, _, Entry) -> true
    ; type_error(address, Node) ),
    copy_term(Plain-Goals, Copy-Attributes), maplist(call, Attributes), Term = Copy.

trie_property(Trie, Property) :-
    system_tables:view(Trie), !,
    ( '$handle'(Trie, table_index, _) -> '$tables'(_,_,Tables), length(Tables,Count)
    ; system_tables:table_info(Trie,_,_,_,Count,_) ),
    Property = value_count(Count).
trie_property(Trie, Property) :-
    current_trie(Trie), '$handle'(Trie, trie, Id), trie(Id, Name),
    entry(Name, _, _, _, _, _, Entry), property(Property, Entry).
property(value_count(Count), Entry) :- entries(Entry, Count).
property(size(Bytes), Entry) :- predicate_property(system_tries:Entry, size(Bytes)).
entries(Entry, Count) :- predicate_property(system_tries:Entry, number_of_clauses(Found)), !, Count = Found.
entries(_, 0).
