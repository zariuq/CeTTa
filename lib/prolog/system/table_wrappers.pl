% Reflection and explicit execution enter the same table as a direct
% call. The worker supplies the answers of a fresh variant only.
:- module('$tabling', [start_tabling/3, start_subsumptive_tabling/3,
                       start_abstract_tabling/3, start_moded_tabling/5]).
:- autoload(library(lists), [member/2, nth1/4]).
:- meta_predicate start_tabling(+,+,0), start_abstract_tabling(+,+,0),
                  start_moded_tabling(+,+,0,+,?).

start_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_subsumptive_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_abstract_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_moded_tabling(Closure,Head,Worker,Key,Output) :-
    '$table_descriptor'(Head,Closure,mode(Columns)),
    key(Head,Columns,Key,Output),
    '$table_entry'(Closure,Head,Worker).

% The inputs keep the order of the source declaration. Several outputs are one value.
key(Module:Head,Columns,Module:Key,Output) :-
    compound_name_arguments(Head,Name,Args),
    (   integer(Columns) -> N = 1, nth1(Columns,Args,Output,Inputs)
    ;   length(Columns,N), split(Args,1,Columns,Outputs,Inputs),
        Output =.. [s|Outputs]
    ),
    format(atom(Label),'$~w$~d',[Name,N]),
    ( Inputs == [] -> Key=Label ; compound_name_arguments(Key,Label,Inputs) ).
split([], _, _, [], []).
split([X|Xs], I, Columns, Outputs, Inputs) :-
    J is I+1,
    (   Columns = [I|More] -> Outputs = [X|Outputs1], split(Xs, J, More, Outputs1, Inputs)
    ;   Inputs = [X|Inputs1], split(Xs, J, Columns, Outputs, Inputs1)
    ).

instantiated_moded_arg(Values) :- member(Value, Values), nonvar(Value), !, '$uninstantiation_error'(Value).
'$uninstantiation_error'(Value) :- throw(error(uninstantiation_error(Value),_)).
