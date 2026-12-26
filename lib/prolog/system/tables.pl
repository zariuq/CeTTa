:- module(system_tables, [current_table/2, abolish_table_subgoals/1, abolish_module_tables/1,
                          abolish_private_tables/0, abolish_shared_tables/0, abolish_monotonic_tables/0,
                          abolish_nonincremental_tables/0, abolish_nonincremental_tables/1]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- meta_predicate current_table(:, -), abolish_table_subgoals(:).

/* current_table(:Goal, -Table): the goals of the complete tables. Table is a name for one of them. */
current_table(Spec, '$table'(Place)) :-
    strip_module(Spec, Module, Goal),
    (   var(Goal)
    ->  '$tables'(_, _, Tables), member(Place-(Module:Goal), Tables)
    ;   Goal = M:Plain, var(M)
    ->  '$tables'(_, _, Tables), member(Place-(M:Plain), Tables)
    ;   callable(Goal), '$table_variant'(Module, Goal, Place)
    ).

/* All tables whose goal unifies with this one, also those of more general goals. */
abolish_table_subgoals(Spec) :-
    strip_module(Spec, Module, Goal),
    ( callable(Goal) -> functor(Goal, Name, Arity) ; type_error(callable, Module:Goal) ),
    '$tables'(Name, Arity, Tables),
    forall(( member(Place-Found, Tables), Found = Module:Goal ), '$abolish_table'(Place)).

abolish_module_tables(Module) :- must_be(atom, Module), abolish_those(Module, true).
abolish_shared_tables :- abolish_those(_, shared).
abolish_private_tables :- abolish_those(_, private).
abolish_monotonic_tables :- abolish_those(_, monotonic).
abolish_nonincremental_tables :- abolish_those(_, nonincremental).
abolish_nonincremental_tables(Options) :- must_be(list, Options), abolish_those(_, nonincremental).

abolish_those(Module, Kind) :-
    '$tables'(_, _, Tables),
    forall(( member(Place-(Module:Goal), Tables), of_kind(Kind, Module:Goal) ), '$abolish_table'(Place)).
of_kind(true, _).
of_kind(shared, Goal) :- predicate_property(Goal, tabled(shared)).
of_kind(private, Goal) :- \+ predicate_property(Goal, tabled(shared)).
of_kind(monotonic, Goal) :- predicate_property(Goal, monotonic).
of_kind(nonincremental, Goal) :- \+ predicate_property(Goal, incremental).
