:- module(system_terms, [
    sort/4, numbervars/1, numbervars/4, var_number/2, is_most_general_term/1, functor/4,
    term_variables/3, nonground/2,
    (?=)/2, blob/2, current_blob/2, blob_released/1, is_address/1,
    blob_type_property/2, set_blob_type/2, '$skip_list'/3,
    current_atom/1, '$open_length'/3, '$memberchk'/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).

/* memberchk/2 where something waits for a variable and can refuse an element. */
'$memberchk'(X, Xs) :-
    (   Xs == [] -> fail
    ;   nonvar(Xs), \+ Xs = [_|_] -> type_error(list, Xs)
    ;   Xs = [Y|Ys], ( X = Y -> true ; '$memberchk'(X, Ys) )
    ).

/* sort(Key, Order, List, Sorted): Key 0 is the whole term, a number one of
 * its arguments, and a list of numbers the path to a deeper one. In a dict,
 * a key takes the place of a number. Terms with equal keys keep their order. */
sort(Key, Order, List, Sorted) :-
    must_be(atom, Order),
    ( direction(Order, Way, Copies) -> true ; domain_error(order, Order) ),
    sort_key(Key),
    ( Key == 0 -> whole(Way, Copies, List, Result)
    ; sort_input(Copies, List, Input), keyed(Input, Key, Pairs),
      ( Way == up -> keysort(Pairs, Ordered)
      ; reverse(Pairs, Turned), keysort(Turned, Up), reverse(Up, Ordered) ),
      values(Copies, Ordered, Result) ),
    Sorted = Result.

% In a periodic input each key's first occurrence precedes the repeated
% suffix. Keeping every occurrence still requires a finite list.
sort_input(one, List, Input) :-
    \+ is_list(List), '$skip_list'(N, List, Tail), nonvar(Tail), Tail = [_|_], !,
    length(Input, N), append(Input, _, List).
sort_input(_, List, List) :- must_be(list, List).

direction(@<, up, one).      direction(<, up, one).
direction(@=<, up, all).     direction(=<, up, all).
direction(@>, down, one).    direction(>, down, one).
direction(@>=, down, all).   direction(>=, down, all).

sort_key(Key) :- var(Key), !, instantiation_error(Key).
sort_key(Key) :- integer(Key), !, ( Key < 0 -> domain_error(not_less_than_one, Key) ; true ).
sort_key(Key) :- atom(Key), !.
sort_key(Key) :- is_list(Key), !, key_path(Key).
sort_key(Key) :- type_error(sort_key, Key).
% Something else in a path finds nothing.
key_path([]).
key_path([Key|Keys]) :-
    (   integer(Key) -> ( Key < 1 -> domain_error(not_less_than_one, Key) ; true ) ; atom(Key)   ),
    key_path(Keys).

% direction/3 has already selected both options. Commit to them before
% sorting, so a caller's cleanup sees no retry for a different order.
whole(Way, Copies, List, Sorted) :-
    ( Copies == one -> sort(List, Up) ; msort(List, Up) ),
    ( Way == up -> Sorted = Up ; reverse(Up, Sorted) ).

keyed([], _, []).
keyed([Term|Terms], Key, [Value-Term|Pairs]) :- key_value(Key, Term, Value), keyed(Terms, Key, Pairs).

key_value(_, Term, _) :- var(Term), !, instantiation_error(Term).
key_value([Key], Term, Value) :- !, key_value(Key, Term, Value).
key_value([Key|Keys], Term, Value) :- !, key_value(Key, Term, Part), key_value(Keys, Part, Value).
key_value([], Term, _) :- !, type_error(compound, Term).
key_value(_, Term, _) :- \+ compound(Term), !, type_error(compound, Term).
key_value(Key, Term, Value) :- is_dict(Term), !,
    ( get_dict(Key, Term, Found) -> Value = Found ; existence_error(key, Key, Term) ).
key_value(Key, Term, Value) :- integer(Key), !,
    ( Key > 0, arg(Key, Term, Found) -> Value = Found
    ; throw(error(existence_error(argument, Key, Term), _)) ).
key_value(_, Term, _) :- type_error(dict, Term).

values(all, Pairs, Values) :- all_values(Pairs, Values).
values(one, [], []).
values(one, [Key-Value|Pairs], [Value|Values]) :- first_values(Pairs, Key, Values).
all_values([], []).
all_values([_-Value|Pairs], [Value|Values]) :- all_values(Pairs, Values).
first_values([], _, []).
first_values([Key-Value|Pairs], Last, Values) :-
    ( Key == Last -> Values = Rest ; Values = [Value|Rest] ),
    first_values(Pairs, Key, Rest).

numbervars(Term) :- numbervars(Term, 0, _).

/* Name the variables of a term by numbers from Start. */
numbervars(Term, Start, End, Options) :-
    (   nonvar(Options), Options = [_|_], \+ is_list(Options),
        '$skip_list'(_, Options, Tail), nonvar(Tail), Tail = [_|_]
    ->  type_error(list, Options)
    ;   true
    ),
    '$option_values'(Options, [functor_name-atom, singletons-bool, attvar-atom],
                     [Name, Single, Action], numbervars/4),
    must_be(integer, Start),
    ( var(Name) -> Name = '$VAR' ; true ),
    ( var(Action) -> Action = error ; true ),
    ( memberchk(Action, [error, skip, bind]) -> true ; domain_error(numbervar_option, Options) ),
    % In a cyclic term SWI numbers every free variable, even those
    % outside the cycle. term_singletons/2 itself requires a finite tree.
    ( Single == true, acyclic_term(Term)
    -> term_singletons(Term, Once), number_once(Once, Action, Term, Name)
    ;  true
    ),
    term_variables(Term, Variables),
    number_variables(Variables, Action, Term, Name, Start, Next),
    End = Next.

number_once([], _, _, _).
number_once([Variable|Variables], Action, Term, Name) :-
    ( left_out(Action, Variable, Term) -> true ; Variable =.. [Name, '_'] ),
    number_once(Variables, Action, Term, Name).

number_variables([], _, _, _, Next, Next).
number_variables([Variable|Variables], Action, Term, Name, N, Next) :-
    ( left_out(Action, Variable, Term) -> N1 = N ; Variable =.. [Name, N], N1 is N+1 ),
    number_variables(Variables, Action, Term, Name, N1, Next).

left_out(Action, Variable, Term) :-
    Action \== bind, attvar(Variable),
    ( Action == skip -> true ; type_error(free_of_attvar, Term) ).

var_number(Term, Number) :- nonvar(Term), Term = '$VAR'(N), nonvar(N), Number = N.

/* An atom, or a compound term or list whose arguments are distinct variables. */
is_most_general_term(Term) :- atom(Term), !.
is_most_general_term(Term) :- Term == [], !.
is_most_general_term(Term) :-
    compound(Term),
    ( Term = [_|_] -> is_list(Term), Parts = Term ; compound_name_arguments(Term, _, Parts) ),
    term_variables(Parts, Variables),
    Variables == Parts,
    \+ ( member(Variable, Variables), attvar(Variable) ).

functor(_, _, _, Type) :- nonvar(Type), \+ atom(Type), !, type_error(atom, Type).
functor(Term, Name, Arity, Type) :- nonvar(Term), !,
    (   compound(Term) -> compound_name_arity(Term, N, A), Kind = compound
    ;   N = Term, A = 0, constant_kind(Term, Kind)
    ),
    kind(Type, Kind), Name = N, Arity = A.
functor(_, Name, Arity, _) :- ( var(Name) ; var(Arity) ), !, instantiation_error(Name).
functor(Term, Name, 0, Type) :- !,
    (   Type == compound -> compound_name_arity(Term, Name, 0)
    ;   must_be(atomic, Name), constant_kind(Name, Kind),
        (   Kind == atom, var(Type) -> instantiation_error(Type) ; true   ),
        kind(Type, Kind), Term = Name
    ).
functor(Term, Name, Arity, Type) :-
    must_be(atom, Name),
    must_be(integer, Arity),
    kind(Type, compound),
    compound_name_arity(Term, Name, Arity).

constant_kind(Term, Kind) :- ( ( atom(Term) ; Term == [] ) -> Kind = atom ; Kind = atomic ).
kind(Type, Kind) :- ( Type == callable -> Kind \== atomic ; Type = Kind ).

term_variables(Term, Variables, Tail) :- term_variables(Term, All), append(All, Tail, Variables).
nonground(Term, Variable) :- \+ ground(Term), term_variables(Term, [First|_]), Variable = First.


/* Is it settled whether A and B are equal? */
?=(A, B) :- ( A == B -> true ; \+ unifiable(A, B, _) ).

/* What kind of constant without a syntax of its own this is, or the text of
 * an atom. */
blob(Term, Type) :- nonvar(Term), blob_type(Term, Found), Type = Found.

% A held handle still identifies its type after closing it. Enumeration
% uses the session's directories. An alias in a directory is a text atom.
current_blob(Term, Type) :- nonvar(Term), !, blob(Term, Type).
current_blob(Term, Type) :-
    ( var(Type) -> true ; must_be(atom, Type) ),
    current_handle(Type, Term).

current_handle(text, Name) :- current_atom(Name).
current_handle(reserved_symbol, []).
current_handle(thread, T) :- thread_property(T, id(_)), '$task_handle'(T).
current_handle(message_queue, Q) :- message_queue_property(Q, size(_)), '$queue_handle'(Q).
current_handle(mutex, M) :- mutex_property(M, status(_)), '$mutex_handle'(M).
current_handle(stream, S) :- stream_property(S, mode(_)), '$stream_handle'(S).
current_handle(db_snapshot, S) :- '$snapshot_handles'(S).
current_handle(trie, T) :- current_trie(T).
current_handle(locale, L) :- '$locale_handles'(Locales), member(L, Locales).

blob_type([], reserved_symbol) :- !.
blob_type(Handle, closure) :- '$table_handle'(Handle), !.
blob_type(Handle, db_snapshot) :- '$snapshot_handle'(Handle), !.
blob_type(Handle, Type) :- '$handle'(Handle, Family, _), !, handle_type(Family, Type).
blob_type(Atom, text) :- atom(Atom), !.
blob_type(Handle, stream) :- '$stream_handle'(Handle), !.
blob_type(Handle, message_queue) :- '$queue_handle'(Handle), !.
blob_type(Handle, mutex) :- '$mutex_handle'(Handle), !.
blob_type(Handle, thread) :- '$task_handle'(Handle), !.
blob_type(Object, py) :- '$py_is_object'(Object), !.
blob_type(Reference, Type) :-
    atomic(Reference), \+ number(Reference), \+ string(Reference),
    (   clause_property(Reference, predicate(system_database:record/3)) -> Type = record
    ;   Type = clause
    ).

/* The things that this system makes are never taken from under their handles.
 * That is something for libraries in other languages. */
blob_released(_) :- fail.

/* The entry of a trie or a table is known by its place. A program has no way to
 * compute one. */
is_address(X) :- nonvar(X), address(X), !.
address(X) :- '$handle'(X, node, _).
address(X) :- blob(X, clause), clause_property(X, predicate(system_tries:_)).

/* A handle is the same constant wherever it is given out, and refers to its object.
 * The rank is the place of the type in the standard order of terms. */
blob_type_property(Type, Property) :-
    '$blob_types'(Types), length(Types, Count),
    (   var(Type) -> nth1(Place, Types, Type)
    ;   nth1(Place, Types, Type) -> true
    ;   nonvar(Property), ( atom(Type) -> existence_error(blob_type, Type) ; type_error(atom, Type) )
    ),
    Rank is Place-Count+1,
    blob_property(Property, Type, Rank).

blob_property(unique, _, _).
blob_property(text, text, _).
blob_property(nocopy, _, Rank) :- Rank < 0.
blob_property(rank(Rank), _, Rank).
blob_property(padding(Bytes), Type, _) :- ( Type == text -> Bytes = 1 ; Bytes = 0 ).
blob_property(gc_margin(Units), Type, _) :- '$blob_margin'(Type, Units, Units).

set_blob_type(Type, Property) :-
    must_be(atom, Type),
    (   '$blob_types'(Types), memberchk(Type, Types) -> true ; existence_error(blob_type, Type)   ),
    (   var(Property) -> instantiation_error(Property)
    ;   Property = gc_margin(Units) -> '$blob_margin'(Type, _, Units)
    ;   compound(Property), functor(Property, _, 1) -> domain_error(blob_type_property, Property)
    ;   type_error(blob_type_property, Property)
    ).

handle_type(locale, locale).
handle_type(trie, trie).
handle_type(table, trie).
handle_type(table_index, trie).

/* The number of cells before the end of a list, and that end: [] or whatever
 * follows the last cell. In a list that returns to itself it is a cell that
 * comes again. The cell to compare with moves on after 1, 2, 4, ... steps, so
 * that it gets into the cycle and the next one is far enough away. */
'$skip_list'(Length, List, End) :-
    (   nonvar(List), List = [_|Next] -> skip_list(Next, List, 1, 1, 1, N, Rest)
    ;   N = 0, Rest = List
    ),
    Length = N, End = Rest.
skip_list(List, Seen, Left, Power, N0, N, End) :-
    (   nonvar(List), List = [_|Next], \+ same_term(List, Seen)
    ->  N1 is N0+1,
        (   Left =:= 1 -> Power1 is 2*Power, skip_list(Next, List, Power1, Power1, N1, N, End)
        ;   Left1 is Left-1, skip_list(Next, Seen, Left1, Power, N1, N, End)
        )
    ;   N = N0, End = List
    ).

/* The collection before the next goal finds the names that are in use. */
current_atom(Name) :- var(Name), !, '$hold_names', '$current_atom'(Name).
current_atom(Name) :- atom(Name), Name \== [].

/* length/2 of a list whose end something waits for. What that does decides how the
 * list goes on, so its cells are made one by one. */
'$open_length'([], N, N).
'$open_length'([_|T], N, N0) :- N1 is N0+1, '$length'(T, N, N1).
