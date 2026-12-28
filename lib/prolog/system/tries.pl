:- module(system_tries, [
    trie_new/1, trie_destroy/1, is_trie/1, current_trie/1,
    trie_insert/2, trie_insert/3, trie_insert/4, trie_update/3, trie_delete/3, trie_lookup/3,
    trie_gen/2, trie_gen/3, trie_gen_compiled/2, trie_gen_compiled/3, trie_term/2, trie_property/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).

/* '$trie'(Id) stands for a table from terms to values, in which two keys are
 * the same one if they differ only in the names of their variables. Each entry
 * is a clause of a predicate that this trie alone has:
 *     Predicate(Hash, Key, KeyGoals, Value, ValueGoals)
 * The goals put the attributes back on the variables of a term. The first
 * entry decides whether the keys have values, and so the kind of the trie. */
:- dynamic trie/2, kind/2, attributed/1, cyclic/2, unused/1.

trie_new(Trie) :-
    flag(system_tries, Id, Id+1),
    ( retract(unused(Name)) -> true
    ; atom_concat('$trie_', Id, Name), dynamic(system_tries:Name/5) ),
    assertz(trie(Id, Name)),
    Trie = '$trie'(Id).

trie_destroy(Trie) :-
    predicate(Trie, Name), Trie = '$trie'(Id),
    entry(Name, _, _, _, _, _, Entry), retractall(Entry),
    retract(trie(Id, _)), retractall(kind(Id, _)), retractall(attributed(Id)), retractall(cyclic(Id, _)),
    assertz(unused(Name)).

is_trie(Trie) :- nonvar(Trie), Trie = '$trie'(Id), integer(Id), trie(Id, _).
is_trie(Trie) :- nonvar(Trie), system_tables:view(Trie), current_trie(Trie).
current_trie('$trie'(Id)) :- trie(Id, _).
current_trie('$table'(Place)) :- '$tables'(_,_,Tables), member(Place-_,Tables).
current_trie(Trie) :- nonvar(Trie), Trie == '$table_index'(local).

predicate(Trie, Name) :-
    ( var(Trie) -> instantiation_error(Trie)
    ; Trie = '$trie'(Id), integer(Id) -> ( trie(Id, Name) -> true ; existence_error(trie, Trie) )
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
trie_insert(Trie, Key, Value, '$trie_node'(Plain, Goals)) :-
    insert(Trie, map, Key, Value, Plain-Goals).

insert(Trie, Kind, Key, Value, Plain-Goals) :-
    new_key(Trie, Kind, Key, Name, Hash, Plain, Goals),
    (   known(Name, Hash, Plain, Goals, Old, OldGoals)
    ->  plain(Value, New, NewGoals),
        New-NewGoals \=@= Old-OldGoals, permission_error(modify, trie_key, Key)
    ;   add(Trie, Name, Hash, Plain, Goals, Value)
    ).

trie_update(Trie, Key, Value) :-
    new_key(Trie, map, Key, Name, Hash, Plain, Goals),
    ( remove(Trie, Name, Hash, Plain, Goals, _) -> true ; true ),
    add(Trie, Name, Hash, Plain, Goals, Value).

new_key(Trie, Kind, Key, Name, Hash, Plain, Goals) :-
    predicate(Trie, Name), Trie = '$trie'(Id),
    ( kind(Id, Found) -> ( Found == Kind -> true ; permission_error(insert, trie, Trie) ) ; true ),
    ( acyclic_term(Key) -> true ; type_error(acyclic_term, Key) ),
    ( Found == Kind -> true ; assertz(kind(Id, Kind)) ),
    plain(Key, Plain, Goals), variant_hash(Plain-Goals, Hash).

/* The value of an entry has variables of its own. */
add('$trie'(Id), Name, Hash, Plain, Goals, Value0) :-
    ( Goals == [] -> true ; attributed(Id) -> true ; assertz(attributed(Id)) ),
    ( acyclic_term(Value0) -> true ; assertz(cyclic(Id, Hash)) ),
    plain(Value0, Value1, Goals1),
    ( ground(Value1) -> Value = Value1, ValueGoals = Goals1
    ; copy_term_nat(Value1-Goals1, Value-ValueGoals) ),
    entry(Name, Hash, Plain, Goals, Value, ValueGoals, Entry), assertz(Entry).

known(Name, Hash, Plain, Goals, Value, ValueGoals) :-
    entry(Name, Hash, Key, KeyGoals, Value, ValueGoals, Entry),
    call(Entry), Key-KeyGoals =@= Plain-Goals, !.

/* Take the entry of a key away if its value unifies. */
remove('$trie'(Id), Name, Hash, Plain, Goals, Value) :-
    entry(Name, Hash, Key, KeyGoals, Old, OldGoals, Entry),
    clause(Entry, true, Clause), Key-KeyGoals =@= Plain-Goals, !,
    maplist(call, OldGoals), Value = Old,
    erase(Clause), retractall(cyclic(Id, Hash)).

/* The place of a key, if it can be in the trie at all. */
place(Trie, Key, Name, Hash, Plain, Goals) :-
    predicate(Trie, Name), acyclic_term(Key), plain(Key, Plain, Goals), variant_hash(Plain-Goals, Hash).

trie_delete(Trie, Key, Value) :-
    place(Trie, Key, Name, Hash, Plain, Goals), remove(Trie, Name, Hash, Plain, Goals, Value).
trie_lookup(Trie, Key, Value) :-
    system_tables:view(Trie), !,
    system_tables:entry(Trie,Found,Entry), Found =@= Key, !, Value = Entry.
trie_lookup(Trie, Key, Value) :-
    place(Trie, Key, Name, Hash, Plain, Goals),
    known(Name, Hash, Plain, Goals, Found, FoundGoals),
    maplist(call, FoundGoals), Value = Found.

/* Every key that unifies with Key. */
trie_gen(Trie, Key) :- trie_gen(Trie, Key, _).
trie_gen(Trie, Key, Value) :-
    system_tables:view(Trie), !, system_tables:entry(Trie,Key,Value).
trie_gen(Trie, Key, Value) :-
    predicate(Trie, Name), Trie = '$trie'(Id),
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
    ( nonvar(Trie), Trie \= '$trie'(_) -> type_error(trie_or_clause, Trie) ; predicate(Trie, Name) ),
    Trie = '$trie'(Id),
    (   cyclic(Id, Hash), entry(Name, Hash, _, _, Old, Goals, Entry), call(Entry),
        maplist(call, Goals), cyclic_term(Old)
    ->  type_error(acyclic_term, Old)
    ;   true
    ),
    trie_gen(Trie, Key, Value).

/* The node of an entry holds a copy of the key. */
trie_term(Node, Term) :-
    integer(Node), Node > 4294967295, !, system_tables:node_key(Node,Term).
trie_term(Node, Term) :-
    ( var(Node) -> instantiation_error(Node)
    ; Node = '$trie_node'(Plain, Goals) -> true
    ; type_error(address, Node) ),
    copy_term(Plain-Goals, Copy-Attributes), maplist(call, Attributes), Term = Copy.

trie_property(Trie, Property) :-
    system_tables:view(Trie), !,
    ( Trie == '$table_index'(local) -> '$tables'(_,_,Tables), length(Tables,Count)
    ; system_tables:table_info(Trie,_,_,_,Count,_) ),
    Property = value_count(Count).
trie_property(Trie, Property) :-
    current_trie(Trie), Trie = '$trie'(Id), trie(Id, Name),
    entry(Name, _, _, _, _, _, Entry), property(Property, Entry).
property(value_count(Count), Entry) :- entries(Entry, Count).
property(size(Bytes), Entry) :- predicate_property(system_tries:Entry, size(Bytes)).
entries(Entry, Count) :- predicate_property(system_tries:Entry, number_of_clauses(Found)), !, Count = Found.
entries(_, 0).
