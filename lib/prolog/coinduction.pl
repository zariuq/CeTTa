/* Coinductive predicates: a goal holds too if it unifies with one of the same predicate that it is a part
 * of. So p([1|T]) :- p(T) holds for the infinite list of ones. */
:- module(coinduction, [(coinductive)/1, op(1150, fx, coinductive)]).

/* declared(Head, Module, Name): the clauses that the text has for Head are those of Name. */
:- multifile declared/3.
:- dynamic declared/3.

/* :- coinductive Name/Arity, ... stands before the clauses. */
coinductive(Predicates) :- throw(error(context_error(nodirective, coinductive(Predicates)), _)).

declaration(Predicates, _, _, _) :- var(Predicates), throw(error(instantiation_error, _)).
declaration((A, B), Module) --> !, declaration(A, Module), declaration(B, Module).
declaration(Module:Predicates, _) --> !, declaration(Predicates, Module).
declaration(Name/Arity, Module) -->
    { functor(Head0, Name, Arity), Head0 =.. [_|Arguments], atom_concat('coinductive ', Name, Inner),
      Goal =.. [Inner|Arguments], format(atom(Key), '~q', [coinductive(Module:Name/Arity)]) },
    [ (:- multifile(coinduction:declared/3)), coinduction:declared(Head0, Module, Inner),
      (Module:Head0 :- coinduction:within(Key, Head0, Module:Goal)) ].

renamed((Head0 :- Body), (Head :- Body)) :- !, renamed(Head0, Head).
renamed(Module0:Head0, Module:Head) :- !, atom(Module0), renamed(Head0, Module0, Module, Head).
renamed(Head0, Head) :- prolog_load_context(module, Module), renamed(Head0, Module, Module, Head).
renamed(Head0, Module0, Module, Head) :-
    nonvar(Head0),
    (   Head0 = Module1:Head1 -> atom(Module1), renamed(Head1, Module1, Module, Head)
    ;   declared(Head0, Module0, Name), !, Module = Module0,
        Head0 =.. [_|Arguments], Head =.. [Name|Arguments]
    ).

/* Key has the goals of the predicate that are open, the innermost first. */
:- public within/3.
within(Key, Goal, Inner) :-
    ( nb_current(Key, Goals) -> true ; Goals = [] ),
    (   one_of(Goals, Goal)
    ;   b_setval(Key, [Goal|Goals]), call(Inner), b_setval(Key, Goals)
    ).
one_of([Goal0|Goals], Goal) :- ( Goal0 = Goal -> true ; one_of(Goals, Goal) ).

/* The text of a program. These stand last, since they would be asked for the clauses above too. */
:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion((:- coinductive(Predicates)), Clauses) :-
    prolog_load_context(module, Module), coinduction:declaration(Predicates, Module, Clauses, []).
system:term_expansion(Term, Clause) :- coinduction:renamed(Term, Clause).
