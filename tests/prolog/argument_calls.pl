% Calls a predicate with every combination of a fixed table of arguments and writes one line for each
% call: its first answers with their goals that wait, or its error, and what it has written.
% argument_table.py runs this on two engines and compares the lines.
:- use_module(library(lists)).
:- use_module(library(time)).

% The values by the arity. Shared variables are separate cases.
values(0, []).
values(1, [_, a, foo, [], '', "", 0, 1, -1, 3, 1.5, "abc", 'x y', f(x), f(_,b), g(X,X), [1,2,3], [c,a,b,a], [a|_],
           [a-1,b-2], [a=1,b(2)], append/3, user:foo, true, fail, (a,b), (a:-b), 1000000000000000000000, -1.0Inf,
           `ab`, end_of_file, foo:bar(1), [_], [[1],[2]], "1 + 2", '3', -(-(1)), - 1, 1-1, {x}, 'A', 'http://a.b/c?d=e#f']).
values(2, [_, a, [], '', 1, -1, 3, 1.5, "abc", f(x), [1,2,3], [c,a,b,a], [a|_], [a-1,b-2], append/3, true]).
values(3, [_, a, [], 2, "ab", f(x,y), [3,1,2], [a-1]]).
values(4, [_, a, 1, [b,a], f(x)]).
values(5, [_, a, [1]]).
values(6, [_, 1]).
values(7, [_, 1]).
values(8, [_, 1]).

arguments(A, Args) :- A =< 8, !, values(A, Values), length(Args, A), chosen(Args, Values).
arguments(A, Args) :- length(Args, A).
arguments(A, Args) :- length(Args, A), maplist(=(1), Args).
chosen([], _).
chosen([X|Xs], Values) :- member(V, Values), duplicate_term(V, X), chosen(Xs, Values).

% Two arguments that are the same variable.
shared(A, Args) :- A > 1, A < 5, length(Args, A), nth1(I, Args, V), nth1(J, Args, V), I < J.

run(Module, Name, A, File) :- run(Module, Name, A, File, all, 1).

% Of the calls only those with the numbers WHICH, or all. Each gets FACTOR times the usual time and inferences.
run(Module, Name, A, File, Which, Factor) :-
    nb_setval(factor, Factor), Count = count(0),
    open(File, write, Out, [encoding(utf8)]),
    forall(( arguments(A, Args) ; shared(A, Args) ),
           (   arg(1, Count, I), J is I+1, nb_setarg(1, Count, J),
               ( Which == all -> true ; memberchk(I, Which) )
           ->  one(Out, Module, Name, Args)
           ;   true
           )),
    close(Out).

one(Out, Module, Name, Args) :-
    ( Args == [] -> Goal = Name ; Goal =.. [Name|Args] ),
    copy_term(Goal, Shown),
    outcome(Module:Goal, Goal, Outcome),
    line(Out, Shown, Outcome).

outcome(Call, Goal, Outcome) :-
    nb_getval(factor, Factor), Time is 0.5*Factor,
    catch(call_with_time_limit(Time, answers(Call, Goal, Outcome)), E, ( ball(E, B), Outcome = [B] )), !.
outcome(_, _, [failed]).

answers(Call, Goal, Outcome) :-
    with_output_to(string(Text), first_answers(4, Call, Goal, Answers)),
    ( Text == "" -> Outcome = Answers ; Outcome = said(Text, Answers) ).

first_answers(N, Call, Goal, Answers) :-
    State = found(0, []),
    (   catch(limited(Call), E, true),
        (   nonvar(E) -> ball(E, B), arg(2, State, L), nb_setarg(2, State, [B|L])
        ;   copy_term(Goal, Copy, Waiting), ( Waiting == [] -> A = Copy ; A = where(Copy, Waiting) ),
            arg(1, State, C0), arg(2, State, L), C is C0+1, nb_setarg(1, State, C), nb_setarg(2, State, [A|L]),
            C >= N
        ),
        !
    ;   true
    ),
    arg(2, State, Reversed), reverse(Reversed, Answers).

limited(Call) :-
    nb_getval(factor, Factor), Most is 100000*Factor,
    call_with_inference_limit(Call, Most, R), ( R == inference_limit_exceeded -> throw(R) ; true ).

ball(error(E, _), error(E)) :- !.
ball(E, no_end) :- memberchk(E, [time_limit_exceeded, inference_limit_exceeded]), !.
ball(E, ball(E)).

% What came of a call, in a word.
kind([], fails).
kind([no_end|_], endless).
kind([error(_)], raises).
kind([ball(_)], raises).
kind(said(_, Answers), K) :- kind(Answers, K).
kind(_, answers).

line(Out, Goal, Outcome) :-
    kind(Outcome, Kind), !,
    \+ \+ ( numbervars(Goal-Outcome, 23, _, [singletons(false), attvar(skip)]),
            catch(with_output_to(string(S), write_term(Goal => Outcome,
                      [quoted(true), numbervars(true), ignore_ops(false), max_depth(40), attributes(ignore)])),
                  E, ( E = error(F, _) -> format(string(S), "unwritable ~q", [F]) ; S = "unwritable" )),
            split_string(S, "\n", "", Lines), atomic_list_concat(Lines, '\\n', L),
            format(Out, "~w ~w~n", [Kind, L]) ).
