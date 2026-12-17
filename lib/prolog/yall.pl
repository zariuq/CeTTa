:- module(yall, [(>>)/2, (>>)/3, (>>)/4, (>>)/5, (>>)/6, (>>)/7, (>>)/8, (>>)/9, (/)/2, (/)/3, (/)/4, (/)/5, (/)/6, (/)/7, (/)/8, (/)/9]).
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

% Every call freshens the lambda's local variables. Explicit captures
% are reconnected to the original graph before calling its body.
invoke(Free/Params, Body, Args) :- !,
    copy_term(lambda(Free, Params, Body), lambda(Free, Args, Goal)), call(Goal).
invoke(Params, Body, Args) :- copy_term(Params-Body, Args-Goal), call(Goal).
partial(Free, Body, Args) :-
    copy_term(Free-Body, Free-Closure),
    Closure = Module:Call, Call =.. [F|Front],
    lists:append(Front, Args, All), Extended =.. [F|All], call(Module:Extended).
