:- module(yall, [(>>)/2, (>>)/3, (>>)/4, (>>)/5, (>>)/6, (>>)/7, (>>)/8, (>>)/9, (/)/2, (/)/3, (/)/4, (/)/5, (/)/6, (/)/7, (/)/8, (/)/9,
                 is_lambda/1, lambda_calls/2, lambda_calls/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- meta_predicate '>>'(?,0),
                  '>>'(?,:,?),
                  '>>'(?,:,?,?),
                  '>>'(?,:,?,?,?),
                  '>>'(?,:,?,?,?,?),
                  '>>'(?,:,?,?,?,?,?),
                  '>>'(?,:,?,?,?,?,?,?),
                  '>>'(?,:,?,?,?,?,?,?,?),
                  '/'(?,0),
                  '/'(?,1,?),
                  '/'(?,2,?,?),
                  '/'(?,3,?,?,?),
                  '/'(?,4,?,?,?,?),
                  '/'(?,5,?,?,?,?,?),
                  '/'(?,6,?,?,?,?,?,?),
                  '/'(?,7,?,?,?,?,?,?,?).

'>>'(Left, Body) :- invoke(Left, Body, []).
'>>'(Left, Body, A0) :- invoke(Left, Body, [A0]).
'>>'(Left, Body, A0, A1) :- invoke(Left, Body, [A0, A1]).
'>>'(Left, Body, A0, A1, A2) :- invoke(Left, Body, [A0, A1, A2]).
'>>'(Left, Body, A0, A1, A2, A3) :- invoke(Left, Body, [A0, A1, A2, A3]).
'>>'(Left, Body, A0, A1, A2, A3, A4) :- invoke(Left, Body, [A0, A1, A2, A3, A4]).
'>>'(Left, Body, A0, A1, A2, A3, A4, A5) :- invoke(Left, Body, [A0, A1, A2, A3, A4, A5]).
'>>'(Left, Body, A0, A1, A2, A3, A4, A5, A6) :- invoke(Left, Body, [A0, A1, A2, A3, A4, A5, A6]).
'/'(Left, Body) :- partial(Left, Body, []).
'/'(Left, Body, A0) :- partial(Left, Body, [A0]).
'/'(Left, Body, A0, A1) :- partial(Left, Body, [A0, A1]).
'/'(Left, Body, A0, A1, A2) :- partial(Left, Body, [A0, A1, A2]).
'/'(Left, Body, A0, A1, A2, A3) :- partial(Left, Body, [A0, A1, A2, A3]).
'/'(Left, Body, A0, A1, A2, A3, A4) :- partial(Left, Body, [A0, A1, A2, A3, A4]).
'/'(Left, Body, A0, A1, A2, A3, A4, A5) :- partial(Left, Body, [A0, A1, A2, A3, A4, A5]).
'/'(Left, Body, A0, A1, A2, A3, A4, A5, A6) :- partial(Left, Body, [A0, A1, A2, A3, A4, A5, A6]).

% A call copies the lambda, apart from the variables that it declares free. The parameters take the
% first arguments, and the body gets the others. The new variables have no attributes: no goal waits for
% them, and those that are declared free are the caller's again without waking anything.
invoke(Left, Body, Args) :-
    lambda_parts(Left, Free, Params),
    copy_term_nat(l(Free,Params,Body), l(Free,Names,Goal)),
    bind(Names, Args, Rest, Left>>Body),
    apply_to(Goal, Rest).
partial(Free, Body, Args) :-
    free_variables(Free), copy_term_nat(Free-Body, Free-Goal), apply_to(Goal, Args).

lambda_parts(Left, Free, Params) :-
    ( nonvar(Left), Left = F/Ps -> free_variables(F), Free = F, Params = Ps ; Free = {}, Params = Left ),
    must_be(list, Params).
free_variables(Free) :-
    ( var(Free) -> instantiation_error(Free)
    ; is_free(Free) -> true
    ; type_error(lambda_free, Free) ).
is_free({}).
is_free({_}).

bind([], Rest, Rest, _).
bind([X|Xs], Args, Rest, Lambda) :-
    ( Args = [A|As] -> X = A, bind(Xs, As, Rest, Lambda)
    ; domain_error(lambda_parameters, Lambda) ).

apply_to(Goal, []) :- !, call(Goal).
apply_to(Goal, Args) :- Call =.. [call,Goal|Args], call(Call).

is_lambda(Term) :-
    compound(Term), compound_name_arguments(Term, F, [Left,Body|_]), nonvar(Left),
    ( F == (>>) -> ( Left = Free/Params -> nonvar(Free), is_free(Free) ; Params = Left ), is_list(Params)
    ; F == (/), is_free(Left) ),
    is_goal(Body).
is_goal(Goal) :- nonvar(Goal), ( Goal = _:Goal1 -> is_goal(Goal1) ; callable(Goal) ).

% The goal that a call of a lambda runs, and the goal that a call with these further arguments, or this
% many, runs.
lambda_calls(Call, Goal) :-
    compound(Call), compound_name_arguments(Call, F, [Left,Body|Args]),
    compound_name_arguments(Lambda, F, [Left,Body]), lambda_calls(Lambda, Args, Goal).
lambda_calls(Lambda, More, Goal) :-
    ( integer(More) -> length(Args, More) ; must_be(list, More), Args = More ),
    ( var(Lambda) -> instantiation_error(Lambda)
    ; Lambda = Left>>Body ->
      lambda_parts(Left, Free, Params),
      copy_term_nat(l(Free,Params,Body), l(Free,Names,Goal0)), bind(Names, Args, Rest, Lambda)
    ; Lambda = Free/Body, copy_term_nat(Free-Body, Free-Goal0), Rest = Args ),
    extended(Goal0, Rest, Goal).
extended(Goal, Args, Extended) :-
    ( var(Goal) -> instantiation_error(Goal)
    ; Goal = Module:Goal1 -> Extended = Module:Extended1, extended(Goal1, Args, Extended1)
    ; callable(Goal), ( Args == [] -> Extended = Goal
                      ; Goal =.. [F|Front], append(Front, Args, All), Extended =.. [F|All] ) ).

% For tools that look for the calls in a program. What is no lambda, or none yet, calls nothing.
:- multifile prolog:called_by/4.
prolog:called_by(Lambda, yall, _, [Goal]) :- catch(lambda_calls(Lambda, Goal), error(_, _), fail).
