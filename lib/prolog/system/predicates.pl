/* What the libraries that look at programs ask about a predicate, a source and
 * a name. A question about a predicate loads no library to answer it. */
:- module(system_predicates, ['$get_predicate_attribute'/3, '$defined_predicate'/1,
                              '$c_current_predicate'/2, '$flushed_predicate'/1,
                              '$predicate_source_location'/2,
                              '$xr_member'/2, '$free_variable_set'/3, '$is_named_var'/1,
                              '$needs_quotes'/1, '$atom_completions'/2, '$set_typein_module'/1]).
:- meta_predicate '$get_predicate_attribute'(:, +, -), '$defined_predicate'(:),
                  '$c_current_predicate'(?, :), '$flushed_predicate'(:),
                  '$predicate_source_location'(:, -).
:- autoload(library(apply)).
:- autoload(library(lists)).
:- autoload(library(ordsets)).

/* '$get_predicate_attribute'(:Head, +Key, -Value): a mark is 0 or 1. */
'$get_predicate_attribute'(Spec, Key, Value) :-
    strip_module(Spec, Module, Head),
    atom(Module), plain(Head),
    known(Module, Head, Defined),
    atom_argument(Key, '$get_predicate_attribute'/3),
    (   Key == exported
    ->  functor(Head, Name, Arity),
        ( exports(Module, Name/Arity) -> Value0 = 1 ; Value0 = 0 )
    ;   mark(Key, Property)
    ->  ( Defined == 1, predicate_property(Module:Head, Property) -> Value0 = 1 ; Value0 = 0 )
    ;   value(Key, Value0, Property)
    ->  (   Defined == 1 -> once(predicate_property(Module:Head, Property))
        ;   Key == imported -> \+ own(Module, Head), Value0 = user
        ;   Key == last_modified_generation -> Value0 = 0
        )
    ;   Key == defined
    ->  Value0 = Defined
    ;   Key == trace
    ->  ( Defined == 1, predicate_property(Module:Head, notrace) -> Value0 = 0 ; Value0 = 1 )
    ;   throw(error(domain_error(predicate_property, Key),
                    context(system:'$get_predicate_attribute'/3, _)))
    ),
    Value = Value0.

plain(Head) :- callable(Head), \+ Head = _:_.

/* Whether Module sees a predicate, and whether that is defined (1) or only
 * promised by autoload/2 or exported (0). */
known(Module, Head, Defined) :-
    (   defined_for(Module, Head) -> Defined = 1
    ;   (   own(Module, Head)
        ;   sees(Module, user), own(user, Head)
        ;   predicate_property(Home:Head, undefined), Home == Module
        )
    ->  Defined = 0
    ).

/* A question with an unbound module asks what is there and loads nothing. The
 * system's own library files count as loaded. */
defined_for(Module, Head) :-
    (   predicate_property(Home:Head, defined), sees(Module, Home) -> true
    ;   predicate_property(system:Head, built_in)
    ).

/* A module that does not exist yet would see what is in user and system. */
sees(Module, Home) :-
    (   Home == Module -> true
    ;   current_module(Module) -> once(default_module(Module, Home))
    ;   memberchk(Home, [user, system])
    ).

/* The module has the predicate itself or by an import. */
has(Module, Head) :-
    (   predicate_property(Home:Head, defined), Home == Module -> true
    ;   Module == system, predicate_property(system:Head, built_in)
    ).

/* The same, or it is promised the predicate or exports it. */
own(Module, Head) :-
    (   has(Module, Head) -> true
    ;   functor(Head, Name, Arity),
        (   exports(Module, Name/Arity) -> true
        ;   current_predicate(Module:Name/Arity), \+ defined_for(Module, Head)
        )
    ).

mark(system, built_in).
mark(Key, Key) :-
    memberchk(Key, [foreign, (dynamic), (multifile), (discontiguous), transparent, (public),
                    (volatile), (thread_local), noprofile, iso, ssu, det, non_terminal,
                    quasi_quotation_syntax]).

exports(Module, PI) :- module_property(Module, exports(PIs)), memberchk(PI, PIs).

value(imported, Home, imported_from(Home)).
value((meta_predicate), Declaration, meta_predicate(Declaration)).
value(tabled, 1, tabled).
value(Key, Value, Property) :-
    memberchk(Key, [number_of_clauses, number_of_rules, last_modified_generation, file, line_count,
                    size]),
    Property =.. [Key, Value].

atom_argument(Key, PI) :-
    (   atom(Key) -> true
    ;   var(Key) -> throw(error(instantiation_error, context(system:PI, _)))
    ;   throw(error(type_error(atom, Key), context(system:PI, _)))
    ).

'$defined_predicate'(Head) :- '$get_predicate_attribute'(Head, defined, 1).

/* '$c_current_predicate'(?Name, :Head): what the module itself defines,
 * imports, is promised or exports, not what it sees through user and system. */
'$c_current_predicate'(Name, Spec) :-
    strip_module(Spec, Module, Head),
    atom(Module), ( var(Name) -> true ; atom(Name) ),
    (   nonvar(Head) -> plain(Head), functor(Head, Name, _), own(Module, Head)
    ;   predicate_property(Module:Head, defined), functor(Head, Name, _)
    ;   module_property(Module, exports(PIs)), member(Name/Arity, PIs), functor(Head, Name, Arity),
        \+ has(Module, Head)
    ).

/* '$flushed_predicate'(:Head): the same for one predicate with a definition, in
 * the middle of its file as well. */
'$flushed_predicate'(Spec) :-
    strip_module(Spec, Module, Head),
    (   Head == [] -> fail
    ;   callable(Head) -> atom(Module), plain(Head), has(Module, Head)
    ;   var(Module) -> fail
    ;   (   Module \== user -> Error = type_error(callable, Module:Head)
        ;   var(Head) -> Error = instantiation_error
        ;   Error = type_error(callable, Head)
        ),
        throw(error(Error, context(system:'$flushed_predicate'/1, _)))
    ).

'$predicate_source_location'(Spec, File:Line) :-
    strip_module(Spec, Module, Head),
    (   var(Head) -> current_predicate(_, Module:Head) ; plain(Head)   ),
    predicate_property(Module:Head, file(File0)),
    predicate_property(Module:Head, line_count(Line0)), !,
    File = File0, Line = Line0.

/* '$xr_member'(+Clause, ?What): What the clause has or calls: an atom, a term
 * f(_,...) for a functor, Module:Head for a predicate that its body calls, or
 * Head alone in an answer if the predicate belongs to user. */
'$xr_member'(Clause, What) :-
    (   var(Clause) -> throw(error(instantiation_error, context(system:'$xr_member'/2, _)))
    ;   catch(clause_property(Clause, _), _, fail) -> true
    ;   throw(error(type_error(db_reference, Clause), context(system:'$xr_member'/2, _)))
    ),
    clause(Module:Head, Body, Clause), !,
    (   var(What)
    ->  (   inside(Head, What)
        ;   mentioned(Body, Module, Found),
            (   Found = called(From, Goal)
            ->  own_home(From, Goal, Home),
                ( Home == user -> What = Goal ; What = Home:Goal )
            ;   Found = has(What)
            )
        )
    ;   What = _:_
    ->  strip_module(What, From, Goal),
        atom(From), plain(Goal), own_home(From, Goal, Home),
        once(( mentioned(Body, Module, called(Caller, Found)),
               subsumes_term(Found, Goal), ( Caller == From ; reaches(Caller, Found, Home) ) ))
    ;   once(( ( inside(Head, Found) ; mentioned(Body, Module, has(Found)) ),
               subsumes_term(Found, What) ))
    ).

reaches(Module, Goal, Home) :- own_home(Module, Goal, Home), !.
reaches(Module, Goal, Home) :- functor(Goal, Name, Arity), '$home_module'(Module, Name, Arity, Home).

mentioned(Goal, _, _) :- var(Goal), !, fail.
mentioned(true, _, _) :- !, fail.
mentioned(!, _, _) :- !, fail.
mentioned(Goal, Module, What) :-
    control(Goal, Parts), !, member(Part, Parts), mentioned(Part, Module, What).
mentioned(Home:Goal, _, What) :- atom(Home), !, ( What = has(Home) ; mentioned(Goal, Home, What) ).
mentioned(Goal, _, has(What)) :- inside(Goal, What).
mentioned(Goal, Module, called(Home, General)) :-
    plain(Goal), Goal \= call(_),
    functor(Goal, Name, Arity), functor(General, Name, Arity),
    (   predicate_property(system:General, built_in), \+ own(Module, General)
    ->  Home = system
    ;   Home = Module
    ).

/* The module that has Head for Module, by a definition or an import of its
 * own. What it sees through user can change. */
own_home(Module, Head, Home) :-
    (   has(Module, Head), predicate_property(Module:Head, imported_from(Home0))
    ->  Home = Home0
    ;   Home = Module
    ).

control((A, B), [A, B]).
control((A ; B), [A, B]).
control((A -> B), [A, B]).
control((A *-> B), [A, B]).
control(\+ A, [A]).

inside(Term, What) :-
    compound(Term), arg(_, Term, Part),
    (   atom(Part) -> Part \== [], What = Part
    ;   compound(Part),
        (   \+ Part = [_|_], compound_name_arity(Part, Name, Arity), compound_name_arity(What, Name, Arity)
        ;   inside(Part, What)
        )
    ).

/* '$free_variable_set'(+Goal, -Inner, -Variables): Inner is Goal without the
 * quantifiers Var^ before it, and Variables has the form v(Variable, ...) with
 * the variables of Inner that none of them binds. The innermost module stays. */
'$free_variable_set'(Goal, Inner, Variables) :-
    inner(Goal, [], Bound, none, Inner0),
    term_variables(Bound, Bs0), sort(Bs0, Bs),
    term_variables(Inner0, All), exclude(bound(Bs), All, Free),
    ( Free == [] -> Variables0 = v ; compound_name_arguments(Variables0, v, Free) ),
    Inner = Inner0, Variables = Variables0.

bound(Bs, Variable) :- ord_memberchk(Variable, Bs).

inner(Goal, Bound, All, Module, Inner) :-
    (   nonvar(Goal), Goal = Variable^Goal1 -> inner(Goal1, [Variable|Bound], All, Module, Inner)
    ;   nonvar(Goal), Goal = Module1:Goal1
    ->  ( atom(Module1) -> Module2 = module(Module1) ; Module2 = Module ),
        inner(Goal1, Bound, All, Module2, Inner)
    ;   All = Bound,
        ( Module = module(Name) -> Inner = Name:Goal ; Inner = Goal )
    ).

/* '$is_named_var'(+Name): not _, and not _ before a capital, a digit or _. */
'$is_named_var'(Name) :-
    atom_argument(Name, '$is_named_var'/1),
    \+ (   sub_atom(Name, 0, 1, After, '_'),
           ( After == 0 -> true ; sub_atom(Name, 1, 1, _, Next), hides(Next) )
       ).

hides('_') :- !.
hides(Next) :- char_type(Next, upper) -> true ; char_type(Next, digit(_)).

/* '$needs_quotes'(+Atom): its text alone does not read as the atom. */
'$needs_quotes'(Atom) :-
    (   Atom == [] -> true
    ;   atom_argument(Atom, '$needs_quotes'/1), Atom \== '.',
        format(string(Text), '~q', [Atom]), sub_string(Text, 0, 1, _, "'")
    ).

/* '$atom_completions'(+Prefix, -Atoms): at most 256 names that begin so. */
'$atom_completions'(Text, Atoms) :-
    (   var(Text) -> throw(error(instantiation_error, context(system:'$atom_completions'/2, _)))
    ;   ( atomic(Text) ; is_list(Text) ), catch(atom_string(Prefix, Text), _, fail) -> true
    ;   throw(error(type_error(string, Text), context(system:'$atom_completions'/2, _)))
    ),
    findall(Atom, limited(256, completion(Prefix, Atom)), Found),
    sort(Found, Atoms).

:- meta_predicate limited(+, 0).
limited(Most, Goal) :-
    Count = count(0),
    call(Goal),
    arg(1, Count, Before), Now is Before+1, nb_setarg(1, Count, Now),
    ( Now >= Most -> ! ; true ).

completion(Prefix, Atom) :-
    current_atom(Atom), atom(Atom), Atom \== '', sub_atom(Atom, 0, _, _, Prefix),
    \+ ( sub_atom(Atom, _, 1, _, Char), \+ char_type(Char, csym) ).

'$set_typein_module'(Module) :-
    atom_argument(Module, '$set_typein_module'/1),
    (   current_module(Module) -> true
    ;   '$set_source_module'(Old, Module), '$set_source_module'(Old)
    ),
    module(Module).
