/* The recorded database, clauses by their place in a predicate, and what else
 * concerns predicates and clauses as a whole. */
:- module(system_database, [recorda/2, recorda/3, recordz/2, recordz/3, recorded/2, recorded/3,
                            current_key/1, instance/2, get_flag/2, set_flag/2,
                            abolish/2, copy_predicate_clauses/2, current_predicate/2, apply/2, rule/2, rule/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- meta_predicate abolish(:, +), copy_predicate_clauses(:, :), current_predicate(?, :),
                  apply(:, +), rule(:, -), rule(:, -, ?).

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

/* The goals of the copies belong to the module of the copy. */
copy_predicate_clauses(From, To) :-
    '$indicated'(From, FromModule0, FromName, Arity, copy_predicate_clauses/2),
    '$indicated'(To, Module, Name, ToArity, copy_predicate_clauses/2),
    functor(FromHead, FromName, Arity), functor(Head, Name, ToArity),
    (   predicate_property(FromModule0:FromHead, defined),      % loads what a library has
        predicate_property(FromModule0:FromHead, implementation_module(FromModule))
    ->  true
    ;   FromModule = FromModule0
    ),
    (   '$defined_predicate'(Module:Head), '$home_module'(Module, Name, ToArity, Home),
        \+ inherited(Module, Head, Home)
    ->  (   predicate_property(Module:Head, dynamic) -> Copies = there
        ;   memberchk(Home, [user, system]) -> Copies = static(Name/ToArity)
        ;   Copies = static(Home:Name/ToArity)
        )
    ;   Copies = new
    ),
    (   Copies = static(Static) -> not_copied(permission_error(modify, static_procedure, Static))
    ;   Arity =\= ToArity -> not_copied(domain_error(predicate_of_arity(Arity), Module:Name/ToArity))
    ;   Copies == new -> retractall(Module:Head)            % now it is dynamic
    ;   true
    ),
    catch(findall(FromHead-Body, clause(FromModule:FromHead, Body), Clauses),
          error(Error, _),
          not_copied(Error)),
    forall(( member(FromHead-Body, Clauses), renamed(FromHead, Name, Copy) ),
           assertz(Module:(Copy :- Body))).

not_copied(Error) :- throw(error(Error, context(system:copy_predicate_clauses/2, _))).

% What a module sees because user has it does not keep it from having its own.
inherited(Module, Head, Home) :-
    Module \== user, Home \== Module, Home \== system,
    predicate_property(user:Head, implementation_module(Home)).

renamed(Head0, Name, Head) :-
    (   atom(Head0) -> Head = Name
    ;   compound_name_arguments(Head0, _, Args), compound_name_arguments(Head, Name, Args)
    ).

/* A given head can also come from a module that this one inherits from, or
 * from a library that is loaded when it is called. */
current_predicate(Name, Module0:Spec) :-
    (   nonvar(Spec), Spec = Module:Head -> true ; Module = Module0, Head = Spec   ),
    (   nonvar(Module), nonvar(Spec), Spec = _:Inner, nonvar(Inner), Inner = _:_
    ->  current_predicate(Name, Spec)
    ;   nonvar(Head)
    ->  callable(Head), named(Head, Name, Arity),
        (   var(Module) -> current_predicate(Module:Name/Arity)
        ;   current_predicate(Module:Name/Arity) -> true
        ;   predicate_property(Module:Head, visible)
        )
    ;   ( var(Name) ; atom(Name) ), !,
        current_predicate(Module:Name/Arity), functor(Head, Name, Arity),
        ( Module == system -> true ; \+ predicate_property(Module:Head, built_in) )
    ).

/* rule(:Head, -Rule), rule(:Head, -Rule, ?Reference): a clause as it was
 * written: Head for a fact, Head :- Body, Head => Body or Head, Guard => Body.
 * Without a reference Head only selects the clauses. */
rule(Head, Rule) :- rule(Head, Rule, _, '$rule'/2).
rule(Head, Rule, Reference) :- rule(Head, Rule, Reference, '$rule'/3).

rule(Spec, Rule, Reference, Context) :-
    strip_module(Spec, Module0, Head0),
    (   var(Reference)
    ->  (   var(Head0) -> refuse(instantiation_error, Context)
        ;   Head0 == [] -> fail
        ;   \+ callable(Head0) -> refuse(type_error(callable, Head0), Context)
        ;   named(Head0, Name, Arity), functor(Head, Name, Arity), copy_term_nat(Head0, Selector),
            catch(clause(Module0:Selector, _, Reference), error(Formal, _), refuse(Formal, Context))
        ),
        clause_property(Reference, predicate(Module:_))
    ;   nonvar(Head0), Head0 = Module:Head, var(Module)
    ->  catch(clause_property(Reference, predicate(Module:_)), error(Formal, _), refuse(Formal, Context))
    ;   Module = Module0, Head = Head0
    ),
    catch(clause(Module:Head, Body, Reference), error(Formal, _), refuse(Formal, Context)),
    (   predicate_property(Module:Head, ssu) -> matching(Reference, Head, Body, Rule0)
    ;   Body == true -> Rule0 = Head
    ;   Rule0 = (Head :- Body)
    ),
    Rule = Rule0.

named(Head, Name, Arity) :-
    (   atom(Head) -> Name = Head, Arity = 0 ; compound_name_arity(Head, Name, Arity)   ).

refuse(Formal, Context) :- throw(error(Formal, context(system:Context, _))).

/* A guard is stored as the goals before a cut. */
matching(Reference, Head, Body, Rule) :-
    '$clause_neck'(Reference, Neck),
    (   Neck == (?=>), guarded(Body, Guard, Goals) -> Rule = (Head, Guard => Goals)
    ;   Rule =.. [Neck, Head, Body]
    ).
guarded((Guard, !, Goals), Guard, Goals) :- !.
guarded((Goal, Body), (Goal, Guard), Goals) :- guarded(Body, Guard, Goals).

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
