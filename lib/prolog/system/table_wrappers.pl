% Reflection and explicit execution enter the same table as a direct
% call. The worker supplies the answers of a fresh variant only.
:- module('$tabling', [start_tabling/3, start_subsumptive_tabling/3,
                       start_abstract_tabling/3, start_moded_tabling/5]).
:- autoload(library(lists), [nth1/4]).
:- meta_predicate start_tabling(+,+,0), start_abstract_tabling(+,+,0),
                  start_moded_tabling(+,+,0,+,?).

start_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_subsumptive_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_abstract_tabling(Closure,Head,Worker) :-
    '$table_entry'(Closure,Head,Worker).
start_moded_tabling(Closure,Head,Worker,Key,Output) :-
    '$table_descriptor'(Head,Closure,mode(Column)),
    key(Head,Column,Key,Output),
    '$table_entry'(Closure,Head,Worker).

% A mode-directed call has one positional output and keeps the
% remaining arguments in the order of the source declaration.
key(Module:Head,Column,Module:Key,Output) :-
    compound_name_arguments(Head,Name,Args),
    nth1(Column,Args,Output,Inputs),
    length(Inputs,N),
    format(atom(Label),'$~w$~d',[Name,N]),
    ( N=:=0 -> Key=Label ; compound_name_arguments(Key,Label,Inputs) ).

'$uninstantiation_error'(Value) :- throw(error(uninstantiation_error(Value),_)).
