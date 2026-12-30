:- module(xsb_curr_sym, [subgoal_property/2]).
:- use_module(library(increval)).
:- use_module(library(lists)).
:- meta_predicate subgoal_property(:, ?).
% The goals of tables that have a property, or all those of a list.
subgoal_property(Goal, Wanted) :-
    ( is_list(Wanted) -> Properties = Wanted ; Properties = [Wanted] ),
    current_table(Goal, _),
    forall(member(Property, Properties), has(Goal, Property)).
has(Goal, incremental) :- predicate_property(Goal, incremental).
has(Goal, invalid) :- incr_is_invalid(Goal).
