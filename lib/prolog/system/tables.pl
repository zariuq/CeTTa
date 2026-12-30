:- module(system_tables, [not_exists/1, tabled_call/1, undefined/0, current_table/2,
                          radial_restraint/0, answer_count_restraint/0, '$table_tripwire'/3,
                          '$table_question'/5, '$table_substitution'/6,
                          '$tbl_local_variant_table'/1, '$tbl_table_status'/4, '$tbl_trienode'/1,
                          '$push_tables'/1, '$join_outputs'/4,
                          '$idg_forced'/1, '$idg_mono_affects_lazy'/5,
                          abolish_table_subgoals/1, abolish_module_tables/1,
                          abolish_private_tables/0, abolish_shared_tables/0, abolish_monotonic_tables/0,
                          abolish_nonincremental_tables/0, abolish_nonincremental_tables/1]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- autoload(library(option), [option/3]).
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
    strip_module(Goal, Module, Plain),
    (   var(Plain)
    ->  throw(error(instantiation_error,context(system:tabled_call/1,_)))
    ;   callable(Plain)
    ->  ( Module == system_tables -> call(system:Plain) ; call(Module:Plain) )
    ;   throw(error(type_error(callable,Plain),context(system:tabled_call/1,_)))
    ).
not_exists(Goal) :-
    ( ground(Goal), predicate_property(Goal, tabled)
    -> tnot(Goal)
    ;  tnot(tabled_call(Goal))
    ).

/* current_table(:Goal, -Table): the goals of the complete tables. Table is a name for one of them. */
current_table(Spec, Table) :-
    strip_module(Spec, Module, Goal),
    (   var(Table) -> true ; '$handle'(Table, table, Place)   ),
    (   var(Goal)
    ->  '$tables'(_, _, Tables), member(Place-(Module:Goal), Tables)
    ;   Goal = M:Plain
    ->  ( var(M) -> true ; type_error(atom, M) ),
        '$tables'(_, _, Tables), member(Place-(M:Plain), Tables)
    ;   callable(Goal), '$table_variant'(Module, Goal, Place)
    ),
    '$handle'(Table, table, Place).

% Read-only views of the same call and answer stores used for execution.
% Construct the return template before unifying a row or a caller's
% filter. A repeated variable occupies one position. A selected output
% has a separate position after the input variables.
'$tbl_local_variant_table'(Index) :- '$handle'(Index, table_index, 0).
'$tbl_trienode'('C\'trienode\''). % what a table without a selected output gives for it

'$tbl_table_status'('$source'(From), dynamic, Source, Skeleton) :- !,
    copy_term(From,Source), term_variables(Source,Vars), Skeleton =.. [ret|Vars].
'$tbl_table_status'(Trie, Status, M:Wrapper, Skeleton) :-
    table_info(Trie,M,Head,Status,_,Column),
    shape(Head,Column,Wrapper,Skeleton,_).

'$idg_forced'(Table) :- '$handle'(Table,table,Place), '$table_inputs'(Place,forced,true).

% Each edge names the source pattern and the call that consumes its
% updates. The queued clause references retain insertion order.
'$idg_mono_affects_lazy'(Table,'$source'(Input),Dependency,Ref,Answers) :-
    '$handle'(Table,table,Place),
    '$table_details'(Place,M,Goal,_,_,Column),
    '$table_inputs'(Place,queued,Pending),
    nth1(I,Pending,Input-Answers), node(Place,I,Ref),
    shape(Goal,Column,_,_,Return),
    Dependency = dependency(Input,M:Goal,Return).

table_info(Trie,M,Head,Status,Count,Column) :-
    ( '$handle'(Trie,table,Place) -> '$table_details'(Place,M,Head,Status,Count,Column)
    ; var(Trie) -> instantiation_error(Trie)
    ; type_error(trie,Trie)
    ).

shape(Head,0,Head,Skeleton,Skeleton) :- !,
    question_variables(Head,Vars), Skeleton =.. [ret|Vars].
shape(Head,Columns,Wrapper,Skeleton,Return) :-
    '$tabling':key(user:Head,Columns,_:Wrapper,Output),
    question_variables(Wrapper,Vars),
    Skeleton =.. [ret|Vars], append(Vars,[Output],All), Return =.. [ret|All].

% Constraints belong to the question. The variables in those of a variable come right after it.
question_variables(Term,Vars) :- term_attvars(Term,[]), !, term_variables(Term,Vars).
question_variables(Term,Vars) :-
    term_variables(Term,Own), empty_assoc(None), with_inner(Own,None,_,Vars,[]).
with_inner([],Seen,Seen) --> [].
with_inner([V|Vs],Seen0,Seen) -->
    (   { get_assoc(V,Seen0,_) } -> { Seen1 = Seen0 }
    ;   [V], { put_assoc(V,Seen0,true,Seen2) },
        (   { attvar(V) } -> { get_attrs(V,As), term_variables(As,Inner) }, with_inner(Inner,Seen2,Seen1)
        ;   { Seen1 = Seen2 }
        )
    ),
    with_inner(Vs,Seen1,Seen).

/* '$join_outputs'(+Modes, +Old, +New, -Joined): each output by its mode. */
'$join_outputs'(Modes, Old, New, Joined) :-
    Old =.. [_|Olds], New =.. [_|News], Joined =.. [_|All],
    joined(Modes, Olds, News, All).
joined([], [], [], []).
joined([Mode|Modes], [Old|Olds], [New|News], [Joined|All]) :-
    joined_by(Mode, Old, New, Joined), !,
    joined(Modes, Olds, News, All).
joined_by(min, Old, New, Least) :- ( New @< Old -> Least = New ; Least = Old ).
joined_by(max, Old, New, Most) :- ( New @> Old -> Most = New ; Most = Old ).
joined_by(first, Old, _, Old).
joined_by(last, _, New, New).
joined_by(sum, Old, New, Sum) :- Sum is Old+New.
joined_by(lattice(Join), Old, New, Joined) :- call(Join, Old, New, Joined).
joined_by(po(Better), Old, New, Best) :- ( call(Better, New, Old) -> Best = New ; Best = Old ).

% An answer brings its own constraints. They replace those of the question.
answer(Trie,Context,M:Head,Wrapper,Skeleton,Return,Body,Row) :-
    table_info(Trie,M,Head0,_,_,Column),
    shape(Head0,Column,Wrapper0,Skeleton0,Return0),
    term_attvars(Head0,Vars), maplist(get_attrs,Vars,Constraints),
    copy_term_nat(q(Head0,Wrapper0,Skeleton0,Return0,Vars,Constraints),
                  q(Head,Wrapper,Skeleton1,Return1,Vars1,Constraints1)),
    '$handle'(Trie,table,Place),
    '$answer_condition'(Place,Head,Context,Body,Row),
    maplist(inner_variables,Vars1,Constraints1),
    Skeleton = Skeleton1, Return = Return1.
inner_variables(Var,Constraints) :-
    (   attvar(Var), get_attrs(Var,New), subsumes_term(Constraints,New) -> Constraints = New ; true   ).

view(Trie) :- '$handle'(Trie,Family,_), memberchk(Family,[table,table_index]).
entry(Trie,Key,Value) :-
    (   '$handle'(Trie,table_index,_)
    ->  '$tables'(_,_,Tables), member(Place-Key,Tables), '$handle'(Value,table,Place)
    ;   '$tbl_trienode'(Value), answer(Trie,user,_,_,Key,_,_,_)
    ).

% A node is known by its table and its place there.
node(Place,Row,Node) :- Number is ((Place+1)<<32)+Row, '$handle'(Node,node,Number).
node_key(Node,Key) :-
    '$handle'(Node,node,Number), Place is (Number>>32)-1, Row is Number /\ 4294967295,
    '$handle'(Trie,table,Place), answer(Trie,user,_,_,Key,_,_,Row).

% The clause Ref was added to a relation. All handles are taken before the first table is
% refreshed, which can replace the others.
'$push_tables'(Ref) :-
    '$table_readers'(Ref,Readers),
    forall(member(Reader,Readers),deliver(Reader,Ref)).

deliver(reader(_,Goal,ordinary),_) :- ignore(Goal).
deliver(reader(Old,M:Head,watched),Ref) :-
    ( '$table_variant'(M,Head,Old) -> \+ \+ ignore(M:Head) ; true ),
    ( '$table_variant'(M,Head,Now)
    -> catch(notify(Old,Now,M,Head),Ball,(ignore('$take_out'(Ref)),throw(Ball)))
    ; true ).

% An observer that fails stops its chain without vetoing the answer.
notify(Old,Now,M,Head) :-
    '$table_additions'(Now,Old,Answers),functor(Head,Name,Arity),
    forall(member(Answer,Answers),ignore('$event'(M:Name/Arity,[new_answer,M:Answer]))).

/* All tables whose goal unifies with this one, also those of more general goals. */
abolish_table_subgoals(Spec) :-
    strip_module(Spec, _, Goal), nonvar(Goal), Goal = Module:Plain, var(Module), !,
    forall(( '$tables'(_, _, Tables), member(Place-(_:Plain), Tables) ), '$abolish_table'(Place)).
abolish_table_subgoals(Spec) :-
    strip_module(Spec, Module, Goal),
    ( callable(Goal) -> functor(Goal, Name, Arity) ; type_error(callable, Module:Goal) ),
    ( predicate_property(Module:Goal, imported_from(Home)) -> true ; Home = Module ),
    '$tables'(Name, Arity, Tables),
    forall(( member(Place-Found, Tables), Found = Home:Goal ), '$abolish_table'(Place)).

abolish_module_tables(Module) :- must_be(atom, Module), abolish_those(Module, true).
abolish_shared_tables :- abolish_those(_, shared).
abolish_private_tables :- abolish_those(_, private).
abolish_monotonic_tables :- abolish_those(_, monotonic).
abolish_nonincremental_tables :- abolish_nonincremental_tables([]).
abolish_nonincremental_tables(Options) :-
    ( var(Options) -> Action = error
    ; Options = on_incomplete(Action) -> true
    ; '$options'(Options, List), option(on_incomplete(Action), List, error)
    ),
    (   Action = skip -> true
    ;   '$growing_tables'(_, _, [Place-_|_])
    ->  '$handle'(Table, table, Place), throw(error(permission_error(abolish, incomplete_table, Table), _))
    ;   true
    ),
    abolish_those(_, nonincremental).

abolish_those(Module, Kind) :-
    '$tables'(_, _, Tables),
    forall(( member(Place-(Module:Goal), Tables), of_kind(Kind, Module:Goal) ), '$abolish_table'(Place)).
of_kind(true, _).
of_kind(shared, Goal) :- predicate_property(Goal, tabled(shared)).
of_kind(private, Goal) :- \+ predicate_property(Goal, tabled(shared)).
of_kind(monotonic, Goal) :- predicate_property(Goal, monotonic).
of_kind(nonincremental, Goal) :- \+ predicate_property(Goal, incremental).
