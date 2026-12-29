:- module(system_tables, [not_exists/1, tabled_call/1, undefined/0, current_table/2,
                          radial_restraint/0, answer_count_restraint/0, '$table_tripwire'/3,
                          '$table_question'/5, '$table_substitution'/6,
                          '$tbl_local_variant_table'/1, '$tbl_table_status'/4,
                          '$push_tables'/4,
                          '$idg_forced'/1, '$idg_mono_affects_lazy'/5,
                          abolish_table_subgoals/1, abolish_module_tables/1,
                          abolish_private_tables/0, abolish_shared_tables/0, abolish_monotonic_tables/0,
                          abolish_nonincremental_tables/0, abolish_nonincremental_tables/1]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- meta_predicate current_table(:, -), abolish_table_subgoals(:), not_exists(0).
:- multifile prolog:tripwire/2.
:- multifile prolog:message//1.

'$table_tripwire'(Wire,Context,Action) :-
    ( prolog:tripwire(Wire,Context) -> true
    ; Action == warning -> print_message(warning,tripwire(Wire,Context))
    ; Action == suspend -> print_message(warning,tripwire(Wire,Context)), break
    ; throw(error(resource_error(tripwire(Wire,Context)),_)) ).

prolog:message(tripwire(Wire,Context)) -->
    ['Trapped tripwire ~w for ~p'-[Wire,Context]].

% The engine unifies each return of Selected with the original call.
% Neither generalization nor a tripwire may bind its input.
'$table_question'(Size,Action,Module,Goal,Selected) :-
    size_abstract_term(Size,Goal,Abstract),
    ( Abstract == Goal -> Selected=Goal
    ; Action == abstract -> Selected=Abstract
    ; functor(Goal,Name,Arity), functor(Head,Name,Arity),
      '$table_tripwire'(max_table_subgoal_size,Module:Head,Action), Selected=Goal ).

% Match the copy of the input skeleton to the proof. Only the values
% of the original holes are subject to an answer restraint. The input
% itself may be large, and one variable may occur in several fields.
'$table_substitution'(Size,Action,Context,Template,Proof,Result) :-
    term_variables(Template,Holes),
    copy_term_nat(Template-Holes,Pattern-Values), Pattern=Proof,
    trim_bindings(Values,Size,Trimmed),
    ( Values == Trimmed -> Result=Proof
    ; Action == fail -> fail
    ; Action == bounded_rationality ->
        Holes=Trimmed, Result=Template, radial_restraint
    ; '$table_tripwire'(max_table_answer_size,Context,Action), Result=Proof ).

trim_bindings([],_,[]).
trim_bindings([X|Xs],Size,[Y|Ys]) :-
    ( var(X) -> X=Y ; size_abstract_term(Size,X,Y) ),
    trim_bindings(Xs,Size,Ys).

% Negating an arbitrary goal needs a table for the existential query.
% For a closed tabled call the predicate already supplies that table.
:- table tabled_call/1, undefined/0, radial_restraint/0, answer_count_restraint/0.
undefined :- tnot(undefined).
radial_restraint :- tnot(radial_restraint).
answer_count_restraint :- tnot(answer_count_restraint).
tabled_call(Goal) :-
    strip_module(Goal, _, Plain),
    (   var(Plain)
    ->  throw(error(instantiation_error,context(system:tabled_call/1,_)))
    ;   callable(Plain)
    ->  call(Goal)
    ;   throw(error(type_error(callable,Plain),context(system:tabled_call/1,_)))
    ).
not_exists(Goal) :-
    ( ground(Goal), predicate_property(Goal, tabled)
    -> tnot(Goal)
    ;  tnot(tabled_call(Goal))
    ).

/* current_table(:Goal, -Table): the goals of the complete tables. Table is a name for one of them. */
current_table(Spec, '$table'(Place)) :-
    strip_module(Spec, Module, Goal),
    (   var(Goal)
    ->  '$tables'(_, _, Tables), member(Place-(Module:Goal), Tables)
    ;   Goal = M:Plain, var(M)
    ->  '$tables'(_, _, Tables), member(Place-(M:Plain), Tables)
    ;   callable(Goal), '$table_variant'(Module, Goal, Place)
    ).

% Read-only views of the same call and answer stores used for execution.
% Construct the return template before unifying a row or a caller's
% filter. A repeated variable occupies one position. A selected output
% has a separate position after the input variables.
'$tbl_local_variant_table'('$table_index'(local)).

'$tbl_table_status'('$source'(From), dynamic, Source, Skeleton) :- !,
    copy_term(From,Source), term_variables(Source,Vars), Skeleton =.. [ret|Vars].
'$tbl_table_status'(Trie, Status, M:Wrapper, Skeleton) :-
    table_info(Trie,M,Head,Status,_,Column),
    shape(Head,Column,Wrapper,Skeleton,_).

'$idg_forced'('$table'(Place)) :- '$table_inputs'(Place,forced,true).

% Each edge names the source pattern and the call that consumes its
% updates. The queued clause references retain insertion order.
'$idg_mono_affects_lazy'('$table'(Place),'$source'(Input),Dependency,Ref,Answers) :-
    '$table_details'(Place,M,Goal,_,_,Column),
    '$table_inputs'(Place,queued,Pending),
    nth1(I,Pending,Input-Answers), node(Place,I,Ref),
    shape(Goal,Column,_,_,Return),
    Dependency = dependency(Input,M:Goal,Return).

table_info(Trie,M,Head,Status,Count,Column) :-
    ( var(Trie) -> instantiation_error(Trie)
    ; Trie = '$table'(Place), integer(Place) ->
        '$table_details'(Place,M,Head,Status,Count,Column)
    ; type_error(trie,Trie)
    ).

shape(Head,0,Head,Skeleton,Skeleton) :- !,
    term_variables(Head,Vars), Skeleton =.. [ret|Vars].
shape(Head,Column,Wrapper,Skeleton,Return) :-
    Head =.. [Name|Args], nth1(Column,Args,Output,Inputs),
    atomic_list_concat(['$',Name,'$1'],WrapperName),
    Wrapper =.. [WrapperName|Inputs], term_variables(Inputs,Vars),
    Skeleton =.. [ret|Vars], append(Vars,[Output],All), Return =.. [ret|All].

answer(Trie,Context,M:Head,Wrapper,Skeleton,Return,Body,Row) :-
    table_info(Trie,M,Head,_,_,Column),
    shape(Head,Column,Wrapper,Skeleton,Return),
    Trie = '$table'(Place),
    '$answer_condition'(Place,Head,Context,Body,Row).

view(Trie) :- nonvar(Trie), (Trie == '$table_index'(local) ; Trie = '$table'(_)).
entry('$table_index'(local),Key,'$table'(Place)) :-
    '$tables'(_,_,Tables), member(Place-Key,Tables).
entry('$table'(Place),Key,'C\'trienode\'') :-
    answer('$table'(Place),user,_,_,Key,_,_,_).

node(Place,Row,Id) :- Id is ((Place+1)<<32)+Row.
node_key(Id,Key) :-
    Id > 0, Place is (Id>>32)-1, Row is Id /\ 4294967295,
    answer('$table'(Place),user,_,_,Key,_,_,Row).

% A listener is a reader, even for a lazy table. Take the old handles
% together, before refreshing the first table can replace the others.
% A lost input requires a full rebuild on demand and gives no event.
'$push_tables'(Module,Name,Arity,Ref) :-
    functor(Source,Name,Arity),
    '$invalid_tables'(_,_,Tables),
    findall(Depth-reader(Place,Goal,Mode),
            ( member(Place-Goal,Tables), predicate_property(Goal,tabled(monotonic)),
              '$table_inputs'(Place,delivery,Mode),
              '$table_inputs'(Place,transitive,Inputs), memberchk(Module:Source,Inputs),
              ( Mode==watched -> true
              ; \+ predicate_property(Goal,lazy),
                \+ (member(Dependency,Inputs),predicate_property(Dependency,lazy)) ),
              length(Inputs,Depth)
            ), Readers),
    keysort(Readers,Ordered),
    ( memberchk(_-reader(_,_,watched),Ordered)
    -> setup_call_cleanup(trie_new(Paths),paths(Ordered,Paths,Keyed),trie_destroy(Paths)),
       keysort(Keyed,Work),forall(member(_-Reader,Work),deliver(Reader,Ref))
    ; forall(member(_-reader(_,Reader,_),Ordered),ignore(Reader)) ).

% In a chain, visit a reader immediately after the answer it reads. In
% a fork, continue down the first arm before starting the next one.
% Entering each variant once also bounds the walk on a cycle.
paths([],_,[]).
paths([_-Reader|More],Paths,[Path-Reader|Rest]) :-
    Reader=reader(Id,Goal,_),
    '$table_inputs'(Id,direct,Inputs),
    findall(Key,(member(Input,Inputs),trie_lookup(Paths,Input,Key)),Parents),
    ( sort(Parents,[Prefix|_]) -> append(Prefix,[Id],Path) ; Path=[Id] ),
    trie_insert(Paths,Goal,Path),paths(More,Paths,Rest).

deliver(reader(Old,M:Head,Mode),Ref) :-
    ( '$table_variant'(M,Head,Old) -> \+ \+ ignore(M:Head) ; true ),
    ( Mode==watched, '$table_variant'(M,Head,Now)
    -> catch(notify(Old,Now,M,Head),Ball,(ignore('$take_out'(Ref)),throw(Ball)))
    ; true ).

% An observer that fails stops its chain without vetoing the answer.
notify(Old,Now,M,Head) :-
    '$table_additions'(Now,Old,Answers),functor(Head,Name,Arity),
    forall(member(Answer,Answers),ignore('$event'(M:Name/Arity,[new_answer,M:Answer]))).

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
