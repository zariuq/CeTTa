% The query and update interface of incremental tables.
:- module(increval,
          [incr_directly_depends/2, incr_trans_depends/2,
           incr_invalid_subgoals/1, incr_is_invalid/1, is_incremental_subgoal/1,
           incr_invalidate_call/1, incr_invalidate_calls/1, incr_table_update/0, incr_propagate_calls/1,
           incr_assert/1, incr_asserta/1, incr_assertz/1, incr_retract/1, incr_retractall/1]).
:- autoload(library(lists), [member/2]).
:- meta_predicate incr_directly_depends(:,:), incr_trans_depends(:,:),
                  incr_is_invalid(:), is_incremental_subgoal(:),
                  incr_invalidate_call(:), incr_invalidate_calls(:), incr_propagate_calls(:),
                  incr_assert(:), incr_asserta(:), incr_assertz(:),
                  incr_retract(:), incr_retractall(:).

% Each endpoint has its own variables. A query with a partially known
% goal can match several recorded variants, including a more general one.
qualified(Spec, Module, Goal) :-
    strip_module(Spec, Context, Term),
    ( nonvar(Term), Term = M:G, var(M) -> Module = M, Goal = G
    ; Module = Context, Goal = Term
    ).

tables_for(Goal, Tables) :-
    ( callable(Goal) -> functor(Goal, Name, Arity) ; true ),
    '$tables'(Name, Arity, Tables).

incr_directly_depends(From, To) :- dependency(From, To, direct).
incr_trans_depends(From, To) :- dependency(From, To, transitive).

dependency(From, To, Kind) :-
    qualified(From, Module, Goal),
    qualified(To, Source, Input),
    tables_for(Goal, Tables),
    member(Place-(Module:Goal), Tables),
    '$table_inputs'(Place, Kind, Inputs),
    member(Source:Input, Inputs).

is_incremental_subgoal(Spec) :-
    qualified(Spec, Module, Goal),
    ( callable(Goal) -> functor(Goal, Name, Arity) ; true ),
    '$incremental_calls'(Name, Arity, Calls),
    member(Module:Goal, Calls).

incr_invalid_subgoals(Goals) :-
    '$invalid_tables'(_, _, Tables),
    findall(Goal, member(_-Goal, Tables), All),
    sort(All, Goals).

incr_is_invalid(Spec) :-
    qualified(Spec, Module, Goal),
    ( callable(Goal) ->
        functor(Goal, Name, Arity),
        '$invalid_tables'(Name, Arity, Tables),
        member(_-(Module:Goal), Tables)
    ; '$tables'(_, _, [_|_]),
      throw(error(type_error(callable,Module:Goal), context(system:'$tbl_implementation'/2,_)))
    ).

incr_invalidate_call(Spec) :- incr_invalidate_calls(Spec).
incr_invalidate_calls(Spec) :-
    qualified(Spec, Module, Goal),
    '$tables'(_, _, Tables),
    forall(( member(Place-Head, Tables),
             ( Head = Module:Goal -> true
             ; '$table_inputs'(Place, direct, Inputs), member(Module:Goal, Inputs)
             ) ),
           '$invalidate_table'(Place)).

% Completion precedes the first answer. A table with no answers is
% complete too, so its failure must not stop the rest of the updates.
incr_table_update :-
    incr_invalid_subgoals(Goals),
    forall(member(Goal, Goals), ignore(call(Goal))).

% An external source supplies the answer itself. A notification alone
% cannot make a missing fact true. Refresh the affected monotonic
% readers and leave unrelated stale results for their own callers.
incr_propagate_calls(Spec) :-
    qualified(Spec, Module, Goal),
    ( nonvar(Goal), predicate_property(Module:Goal, dynamic),
      predicate_property(Module:Goal, monotonic), \+ \+ call(Module:Goal)
    -> '$tables'(_, _, Tables),
       findall(Reader,
               ( member(Place-Reader, Tables),
                 predicate_property(Reader, monotonic),
                 '$table_inputs'(Place, transitive, Inputs),
                 member(Module:Goal, Inputs)
               ), Readers),
       incr_invalidate_calls(Module:Goal),
       forall(member(Reader, Readers), ignore(call(Reader)))
    ; true
    ).

incr_assert(Clause) :- assertz(Clause).
incr_asserta(Clause) :- asserta(Clause).
incr_assertz(Clause) :- assertz(Clause).
incr_retract(Clause) :- retract(Clause).
incr_retractall(Head) :- retractall(Head).
