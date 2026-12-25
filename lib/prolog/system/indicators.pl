/* The predicate that Name/Arity, Name//Arity or a head means in a module, as
 * the built-ins read it that work on predicates. */
:- module(system_indicators, ['$indicated'/5, '$home_module'/4, '$pi_head'/2, '$head_name_arity'/3]).

% '$indicated'(+Qualified, -Module, -Name, -Arity, +Predicate): errors name the
% Predicate that got the term.
'$indicated'(Qualified, Module, Name, Arity, Predicate) :-
    strip_module(Qualified, Module, Term),
    (   var(Term) -> wrong(instantiation_error, Predicate)
    ;   Term = Name0/Arity0 -> checked(Name0, Arity0, 0, Arity, Predicate), Name = Name0
    ;   Term = Name0//Arity0 -> checked(Name0, Arity0, 2, Arity, Predicate), Name = Name0
    ;   compound(Term) -> compound_name_arity(Term, Name, Arity)
    ;   is_name(Term) -> Name = Term, Arity = 0
    ;   wrong(type_error(predicate_indicator, Term), Predicate)
    ).

checked(Name, Arity0, More, Arity, Predicate) :-
    (   var(Name) -> wrong(instantiation_error, Predicate)
    ;   \+ is_name(Name) -> wrong(type_error(atom, Name), Predicate)
    ;   var(Arity0) -> wrong(instantiation_error, Predicate)
    ;   \+ integer(Arity0) -> wrong(type_error(integer, Arity0), Predicate)
    ;   Arity0 < 0 -> wrong(domain_error(not_less_than_zero, Arity0), Predicate)
    ;   Arity is Arity0+More,
        (   current_prolog_flag(max_procedure_arity, Max), Arity > Max
        ->  wrong(representation_error(max_procedure_arity), Predicate)
        ;   true
        )
    ).

is_name(Name) :- ( atom(Name) -> true ; Name == [] ).

wrong(Error, Predicate) :- throw(error(Error, context(system:Predicate, _))).

/* '$home_module'(+Module, +Name, +Arity, -Home): where the predicate is defined
 * that a call in Module finds, or Module itself if there is none yet. No
 * library is loaded for it. */
'$home_module'(Module, Name, Arity, Home) :-
    (   atom(Name),
        ( current_module(Module) -> From = Module ; From = user ),
        current_predicate(From:Name/Arity),
        functor(Head, Name, Arity),
        '$defined_predicate'(From:Head),
        predicate_property(From:Head, implementation_module(Home0))
    ->  Home = Home0
    ;   Home = Module
    ).

/* '$pi_head'(?Indicator, ?Head): Name/Arity or Name//Arity and the head that it
 * means, each with the same modules before it. One of them is known.
 * '$head_name_arity'(?Head, ?Name, ?Arity): the same without modules. */
'$pi_head'(Indicator, Head) :- var(Indicator), var(Head), !, throw(error(instantiation_error, _)).
'$pi_head'(Module:Indicator, Module:Head) :- !, '$pi_head'(Indicator, Head).
'$pi_head'(Name/Arity, Head) :- !, '$head_name_arity'(Head, Name, Arity).
'$pi_head'(Name//Arity0, Head) :- !,
    (   nonvar(Arity0)
    ->  Arity is Arity0+2, '$head_name_arity'(Head, Name, Arity)
    ;   '$head_name_arity'(Head, Name, Arity), Arity0 is Arity-2
    ).
'$pi_head'(Indicator, _) :- throw(error(type_error(predicate_indicator, Indicator), _)).

'$head_name_arity'(Head, Name, Arity) :-
    (   atom(Head) -> Name = Head, Arity = 0
    ;   compound(Head) -> compound_name_arity(Head, Name, Arity)
    ;   nonvar(Head) -> throw(error(type_error(callable, Head), _))
    ;   Arity == 0
    ->  (   is_name(Name) -> Head = Name
        ;   var(Name) -> throw(error(instantiation_error, _))
        ;   throw(error(type_error(atom, Name), _))
        )
    ;   compound_name_arity(Head, Name, Arity)
    ).
