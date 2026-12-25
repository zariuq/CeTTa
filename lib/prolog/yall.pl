:- module(yall, [(>>)/2, (>>)/3, (>>)/4, (>>)/5, (>>)/6, (>>)/7, (>>)/8, (>>)/9, (/)/2, (/)/3, (/)/4, (/)/5, (/)/6, (/)/7, (/)/8, (/)/9,
                 is_lambda/1, lambda_calls/2, lambda_calls/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- meta_predicate '>>'(?,0),
                  '>>'(?,0,?),
                  '>>'(?,0,?,?),
                  '>>'(?,0,?,?,?),
                  '>>'(?,0,?,?,?,?),
                  '>>'(?,0,?,?,?,?,?),
                  '>>'(?,0,?,?,?,?,?,?),
                  '>>'(?,0,?,?,?,?,?,?,?),
                  '/'(?,0),
                  '/'(?,0,?),
                  '/'(?,0,?,?),
                  '/'(?,0,?,?,?),
                  '/'(?,0,?,?,?,?),
                  '/'(?,0,?,?,?,?,?),
                  '/'(?,0,?,?,?,?,?,?),
                  '/'(?,0,?,?,?,?,?,?,?).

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
% first arguments, and the body gets the others.
invoke(Left, Body, Args) :-
    lambda_parts(Left, Free, Params),
    copy_term(l(Free,Params,Body), l(Free,Names,Goal)),
    bind(Names, Args, Rest, Left>>Body),
    apply_to(Goal, Rest).
partial(Free, Body, Args) :-
    free_variables(Free), copy_term(Free-Body, Free-Goal), apply_to(Goal, Args).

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
    compound(Term),
    ( Term = Left>>_ -> nonvar(Left), ( Left = Free/Params -> nonvar(Free), is_free(Free) ; Params = Left ), is_list(Params)
    ; Term = Free/_ -> nonvar(Free), is_free(Free) ).

% The goal that a call with these further arguments, or this many, runs.
lambda_calls(Lambda, Goal) :- lambda_calls(Lambda, 0, Goal).
lambda_calls(Lambda, More, Goal) :-
    ( integer(More) -> length(Args, More) ; Args = More ),
    ( Lambda = Left>>Body ->
      lambda_parts(Left, Free, Params),
      copy_term(l(Free,Params,Body), l(Free,Names,Goal0)), bind(Names, Args, Rest, Lambda)
    ; Lambda = Free/Body -> free_variables(Free), copy_term(Free-Body, Free-Goal0), Rest = Args ),
    extended(Goal0, Rest, Goal).
extended(Goal, [], Goal) :- !.
extended(Module:Goal, Args, Module:Extended) :- !, extended(Goal, Args, Extended).
extended(Goal, Args, Extended) :-
    Goal =.. [F|Front], append(Front, Args, All), Extended =.. [F|All].
