:- module(aggregate, [aggregate/3, aggregate/4, aggregate_all/3, aggregate_all/4, foldall/4,
                      foreach/2, free_variables/4]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(error)).
:- meta_predicate aggregate(?,^,-), aggregate(?,?,^,-), aggregate_all(?,0,-), aggregate_all(?,?,0,-),
                  foldall(2,0,+,-), foreach(0,0).

% The value so far is in a global variable, one for each level of folds within folds. No list of
% all answers is retained.
foldall(Folder, Generate, Initial, Value) :-
    ( nb_current('$foldall', Level) -> true ; Level = 0 ),
    atom_concat('$foldall', Level, Key), Within is Level+1,
    b_setval('$foldall', Within), nb_setval(Key, Initial),
    ( call(Generate), nb_getval(Key, Old), once(call(Folder, Old, Next)), nb_setval(Key, Next), fail
    ; nb_getval(Key, Last) ),
    b_setval('$foldall', Level), nb_setval(Key, []), Value = Last.

% A template is one operation or a term of operations. Each answer gives a value for every
% operation; the operations then combine their values.
aggregate(Template, Goal, Result) :-
    values(Template, Values), bagof(Values, Goal, Answers), combine(Template, Answers, Result).
aggregate(Template, Discriminator, Goal, Result) :-
    values(Template, Values), setof(Discriminator-Values, Goal, Pairs),
    each_value(Pairs, Answers), combine(Template, Answers, Result).
aggregate_all(Template, Discriminator, Goal, Result) :-
    values(Template, Values), findall(Discriminator-Values, Goal, All), sort(All, Pairs),
    each_value(Pairs, Answers), combine(Template, Answers, Result).

% Counting, adding and comparing need no list of the answers.
aggregate_all(Template, Goal, Result) :-
    ( var(Template) -> instantiation_error(Template)
    ; running(Template, How, Value, Last, Result0) ->
      '$fold'(Value, Goal, Last, How), Result = Result0
    ; values(Template, Values), findall(Values, Goal, Answers),
      combine(Template, Answers, Result) ).
running(count, count, x, N, N).
running(sum(E), sum, E, S, S).
running(max(E), max, E, X, X).
running(min(E), min, E, X, X).
running(max(E,W), max_of, E-W, [X-Y], max(X,Y)).
running(min(E,W), min_of, E-W, [X-Y], min(X,Y)).

% The value that one answer gives for an operation.
value(count, x).
value(sum(E), E).
value(max(E), E).
value(min(E), E).
value(max(E,W), E-W).
value(min(E,W), E-W).
value(bag(E), E).
value(set(E), E).

values(Template, Values) :-
    ( nonvar(Template), value(Template, Values) -> true
    ; compound(Template) ->
      compound_name_arguments(Template, _, Operations),
      maplist(one_value, Operations, List), Values = values(List)
    ; one_value(Template, Values) ).
one_value(Operation, Value) :-
    ( var(Operation) -> instantiation_error(Operation)
    ; value(Operation, V) -> Value = V
    ; callable(Operation) -> domain_error(aggregate_template, Operation)
    ; type_error(aggregate_template, Operation) ).

combine(Template, Answers, Result) :-
    ( value(Template, _) -> result(Template, Answers, Result)
    ; compound_name_arguments(Template, Name, Operations),
      columns(Operations, Answers, Results),
      compound_name_arguments(Result, Name, Results) ).
columns([], _, []).
columns([T|Ts], Answers, [R|Rs]) :- column(Answers, Vs, Rest), result(T, Vs, R), columns(Ts, Rest, Rs).
column([], [], []).
column([values([V|Vs])|Answers], [V|Column], [values(Vs)|Rest]) :- column(Answers, Column, Rest).

result(count, Vs, N) :- length(Vs, N).
result(sum(_), Vs, S) :- total(Vs, 0, S).
result(max(_), Vs, X) :- numbers(Vs, Ns), max_list(Ns, X).
result(min(E), Vs, X) :- ( var(E) -> min_list(Vs, X) ; numbers(Vs, Ns), min_list(Ns, X) ).
result(max(_,_), [E-W|Vs], max(X,Y)) :- A is E, extreme(Vs, >, A, W, X, Y).
result(min(_,_), [E-W|Vs], min(X,Y)) :- A is E, extreme(Vs, <, A, W, X, Y).
result(bag(_), Vs, Vs).
result(set(_), Vs, Set) :- sort(Vs, Set).
numbers([], []).
numbers([E|Es], [N|Ns]) :- N is E, numbers(Es, Ns).
total([], S, S).
total([E|Vs], S0, S) :- S1 is S0+E, total(Vs, S1, S).
extreme([], _, X, Y, X, Y).
extreme([E-W|Vs], Order, A, V, X, Y) :-
    B is E,
    ( call(Order, B, A) -> extreme(Vs, Order, B, W, X, Y) ; extreme(Vs, Order, A, V, X, Y) ).
each_value([], []).
each_value([_-V|Pairs], [V|Vs]) :- each_value(Pairs, Vs).

% The conjunction of the instances of Goal, one for each answer of the generator. Only the variables
% that both share are instantiated anew.
foreach(Generator, Goal) :-
    term_variables(Generator, Inner), term_variables(Goal, Outer),
    shared(Inner, Outer, Template), findall(Template, Generator, Instances),
    all_hold(Instances, Template, Goal).
all_hold([], _, _).
all_hold([Instance|Instances], Template, Goal) :-
    term_variables(Goal, Vars), rest(Vars, Template, Others),
    copy_term(Template-Others-Goal, Instance-Others-Copy), call(Copy),
    all_hold(Instances, Template, Goal).
shared([], _, []).
shared([V|Vs], Outer, Shared) :- ( occurs(V, Outer) -> Shared = [V|Rest] ; Shared = Rest ), shared(Vs, Outer, Rest).
rest([], _, []).
rest([V|Vs], Taken, Rest) :- ( occurs(V, Taken) -> Rest = More ; Rest = [V|More] ), rest(Vs, Taken, More).
occurs(V, [W|Ws]) :- ( V == W -> true ; occurs(V, Ws) ).

% The variables that bagof/3 would group by, before those already in the list.
free_variables(Goal, Bound, Old, Vars) :-
    ( var(Goal) -> ( occurs(Goal, Old) -> Vars = Old ; free_of(Goal, Bound) -> Vars = [Goal|Old] ; Vars = Old )
    ; atomic(Goal) -> Vars = Old
    ; binds(Goal, Bound, Inner, Rest) -> free_variables(Inner, Rest, Old, Vars)
    ; compound_name_arguments(Goal, _, Args), free_in_all(Args, Bound, Old, Vars) ).
free_in_all([], _, Vars, Vars).
free_in_all([X|Xs], Bound, Old, Vars) :- free_variables(X, Bound, Old, New), free_in_all(Xs, Bound, New, Vars).
free_of(V, Term) :- term_variables(Term, Vs), \+ occurs(V, Vs).
binds(\+ _, Bound, true, Bound).
binds(V^G, Bound, G, Bound-V).
binds(setof(T,G,S), Bound, G-S, Bound-T).
binds(bagof(T,G,S), Bound, G-S, Bound-T).
binds(findall(_,_,S), Bound, S, Bound).
binds(findall(_,_,S,E), Bound, S-E, Bound).
