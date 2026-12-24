/* The recorded database, clauses by their place in a predicate, and what else
 * concerns predicates and clauses as a whole. */
:- module(system_database, [recorda/2, recorda/3, recordz/2, recordz/3, recorded/2, recorded/3,
                            current_key/1, instance/2, get_flag/2, set_flag/2,
                            abolish/2, copy_predicate_clauses/2, current_predicate/2, apply/2]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(terms)).
:- meta_predicate abolish(:, +), copy_predicate_clauses(:, :), current_predicate(?, :),
                  apply(:, +).

/* A record is a clause record(Key, Term, Rest). The key says of the one that
 * was given only what counts, its name and arity. Rest gives the term its
 * attributes and cycles back. */
:- dynamic record/3, key/1.

recorda(Key, Term) :- recorda(Key, Term, _).
recorda(Key, Term, Reference) :-
    new_record(Key, Term, Reference, Record), asserta(Record, Reference).

recordz(Key, Term) :- recordz(Key, Term, _).
recordz(Key, Term, Reference) :-
    new_record(Key, Term, Reference, Record), assertz(Record, Reference).

new_record(Key0, Term, Reference, record(Key, Plain, Rest)) :-
    known_key(Key0, Key),
    (   var(Reference) -> true ; uninstantiation_error(Reference)   ),
    plain(Term, Plain, Rest),
    (   key(Key) -> true ; assertz(key(Key))   ).

known_key(Key0, Key) :-
    (   var(Key0) -> instantiation_error(Key0)
    ;   ( atom(Key0) ; Key0 == [] ; integer(Key0), abs(Key0) < 1<<63 ) -> Key = Key0
    ;   compound(Key0)
    ->  compound_name_arity(Key0, Name, Arity), compound_name_arity(Key, Name, Arity)
    ;   type_error(key, Key0)
    ).

plain(Term, Plain, Rest) :-
    (   acyclic_term(Term) -> Term1 = Term, Cycles = []
    ;   term_factorized(Term, Term1, Cycles)
    ),
    term_attvars(Term1-Cycles, Variables),
    (   Variables == [] -> Plain = Term1, Rest = Cycles
    ;   maplist(attributes, Variables, Attributes),
        append(Cycles, Attributes, Rest1),
        copy_term_nat(Term1-Rest1, Plain-Rest)
    ).
attributes(Variable, attributes(Variable, Attributes)) :- get_attrs(Variable, Attributes).

completed([]).
completed([X|Rest]) :-
    (   X = attributes(Variable, Attributes) -> put_attrs(Variable, Attributes)
    ;   X = (Part = Part)
    ),
    completed(Rest).

recorded(Key, Term) :- recorded(Key, Term, _).
recorded(Key0, Term, Reference) :-
    (   nonvar(Reference), \+ is_record(Reference) -> type_error(db_reference, Reference)
    ;   nonvar(Key0) -> known_key(Key0, Key)
    ;   Key0 = Key, ( var(Reference) -> key(Key) ; true )
    ),
    clause(record(Key, Plain, Rest), true, Reference),
    completed(Rest),
    Term = Plain.

is_record(Reference) :- clause_property(Reference, predicate(system_database:record/3)).

current_key(Key0) :-
    (   var(Key0) -> key(Key), Key0 = Key ; known_key(Key0, Key), key(Key)   ),
    \+ \+ record(Key, _, _).

instance(Reference, Term) :-
    (   var(Reference) -> instantiation_error(Reference)
    ;   is_record(Reference) -> recorded(_, Term, Reference)
    ;   clause(_:Head, Body, Reference), Term = (Head :- Body)
    ).

/* The numbers and names of flag/3. */
get_flag(Key, Value) :- flag(Key, Old, Old), Value = Old.
set_flag(Key, Value) :-
    (   var(Key) -> instantiation_error(Key) ; true   ),
    (   var(Value) -> instantiation_error(Value)
    ;   ( atom(Value) ; float(Value) ; integer(Value), abs(Value) < 1<<63 ) -> true
    ;   type_error(flag_value, Value)
    ),
    flag(Key, _, Value).

abolish(Module:Name, Arity) :- abolish(Module:Name/Arity).

/* The goals of the copies stay with the module of the original. */
copy_predicate_clauses(From, To) :-
    predicate_named(From, FromModule, FromHead), predicate_named(To, Module, Head),
    functor(FromHead, _, Arity), functor(Head, Name, ToArity),
    (   Arity =:= ToArity -> true
    ;   domain_error(predicate_of_arity(Arity), Module:Name/ToArity)
    ),
    (   predicate_property(Module:Head, defined)
    ->  (   predicate_property(Module:Head, dynamic) -> true
        ;   permission_error(modify, static_procedure, Module:Name/Arity)
        )
    ;   dynamic(Module:Name/Arity)
    ),
    findall(FromHead-Body, clause(FromModule:FromHead, Body), Clauses),
    forall(( member(FromHead-Body, Clauses), renamed(FromHead, Name, Copy) ),
           ( ( FromModule == Module -> Goals = Body ; Goals = FromModule:Body ),
             assertz((Module:Copy :- Goals)) )).

renamed(Head0, Name, Head) :-
    (   atom(Head0) -> Head = Name
    ;   compound_name_arguments(Head0, _, Args), compound_name_arguments(Head, Name, Args)
    ).

predicate_named(Module0:Spec0, Module, Head) :-
    strip_module(Module0:Spec0, Module, Spec),
    (   var(Spec) -> instantiation_error(Spec)
    ;   Spec = Name/Arity
    ->  must_be(callable, Name), must_be(nonneg, Arity), functor(Head, Name, Arity)
    ;   callable(Spec) -> Head = Spec
    ;   type_error(predicate_indicator, Spec)
    ).

/* A given head can also come from a module that this one inherits from. */
current_predicate(Name, Module0:Spec) :-
    (   nonvar(Spec), Spec = Module:Head -> true ; Module = Module0, Head = Spec   ),
    (   nonvar(Module), nonvar(Spec), Spec = _:Inner, nonvar(Inner), Inner = _:_
    ->  current_predicate(Name, Spec)
    ;   nonvar(Head)
    ->  callable(Head), functor(Head, Name, Arity), current_predicate(Module:Name/Arity)
    ;   ( var(Name) ; atom(Name) ), !,
        current_predicate(Module:Name/Arity), functor(Head, Name, Arity),
        ( Module == system -> true ; \+ predicate_property(Module:Head, built_in) )
    ).

apply(Goal0, Extra) :-
    strip_module(Goal0, Module, Goal1),
    (   var(Goal1) -> instantiation_error(Goal1)
    ;   \+ callable(Goal1) -> type_error(callable, Goal1)
    ;   must_be(list, Extra)
    ),
    (   atom(Goal1) -> Name = Goal1, Args = Extra
    ;   compound_name_arguments(Goal1, Name, Args1), append(Args1, Extra, Args)
    ),
    (   Args == [], atom(Goal1) -> Goal = Goal1 ; compound_name_arguments(Goal, Name, Args)   ),
    call(Module:Goal).
