:- module(system_program, [(@)/2, strip_module/3, (dynamic)/2, compile_predicates/1,
                           (initialization)/2, source_location/2]).
:- autoload(library(error)).
:- meta_predicate @(:, +), strip_module(:, -, -), dynamic(:, +), compile_predicates(:),
                  initialization(0, +).

/* The goal finds its predicates in the module of the call. What depends on
 * the context in which it runs belongs to Module. */
@(Goal, Module) :-
    (   Goal = _:Plain, callable(Plain)
    ->  ignore(predicate_property(Goal, file(_)))   % loads what a library has
    ;   true
    ),
    '$goal_at'(Goal, Module, Call),
    call(Call).

strip_module(Term, Module, Plain) :-
    (   Term = M:T, atom(M)
    ->  strip(T, M, Module, Plain)
    ;   Module = user, Plain = Term
    ).

strip(Term, M, Module, Plain) :-
    (   nonvar(Term), Term = Inner:T, atom(Inner)
    ->  strip(T, Inner, Module, Plain)
    ;   Module = M, Plain = Term
    ).

/* dynamic/2 takes a list and what else the predicates are. */
dynamic(Spec, Options) :-
    strip_module(Spec, M, List),
    must_be(list, List), must_be(list, Options),
    dynamic(M:List),
    (   memberchk(thread(Thread), Options), Thread == local -> thread_local(M:List) ; true   ),
    (   memberchk(multifile(Multi), Options), Multi == true -> multifile(M:List) ; true   ),
    (   memberchk(discontiguous(Dis), Options), Dis == true -> discontiguous(M:List) ; true   ).

/* A dynamic predicate becomes static. */
compile_predicates(Spec) :-
    strip_module(Spec, M, List),
    must_be(list, List),
    forall(member(PI, List), compile_predicate(M:PI)).

compile_predicate(Spec) :-
    strip_module(Spec, M, PI),
    (   PI = Name/Arity -> true
    ;   PI = Name//N -> Arity is N+2
    ;   type_error(predicate_indicator, PI)
    ),
    functor(Head, Name, Arity),
    (   predicate_property(M:Head, dynamic)
    ->  findall((Head :- Body), clause(M:Head, Body), Clauses),
        abolish(M:Name/Arity),
        '$static_clauses'(M:Name/Arity, Clauses)
    ;   predicate_property(M:Head, defined)
    ->  true
    ;   existence_error(procedure, M:Name/Arity)
    ).

/* The place of the term that is being loaded. */
source_location(File, Line) :-
    prolog_load_context(term_position, Position),
    prolog_load_context(file, File),
    stream_position_data(line_count, Position, Line).

initialization(Goal, When) :-
    must_be(atom, When),
    (   When == now
    ->  strip_module(Goal, M, Plain),
        (   catch(Goal, Error, true)
        ->  (   var(Error)
            ->  true
            ;   print_message(error, initialization_error(M:Plain, Error, -))
            )
        ;   print_message(warning, initialization_failure(M:Plain, -))
        )
    ;   '$initialization'(Goal, When)
    ).
