% Programs of small functions on numbers, lists, trees and other terms, made by chance. Most clauses
% exclude each other by the first argument, by a guard or by a cut and give each output a value; some
% just do not. The goals call every predicate with every pattern of known arguments, with outputs that
% have a value, are the same variable, stand in an input or are waited for, and where only the first
% answer counts.
:- module(function_programs, [program/3]).
:- use_module(random_programs).
:- use_module(library(lists)).
:- use_module(library(apply)).

chance_of(N) :- below(100, K), K < N.

% What is known in a clause is kept as V-Type: a number (n), a list (l), a tree (b) or any term (t).
% A value of a type is a variable that is known to have it, or else a constant.
of_type([], _, []).
of_type([V-T|K], Type, Vs) :-
    ( ( Type == t ; T == Type ) -> Vs = [V|Vs0] ; Vs = Vs0 ), of_type(K, Type, Vs0).

known(Type, K, V) :-
    of_type(K, Type, Vs), ( Vs \== [], \+ chance_of(15) -> one_of(Vs, V) ; constant(Type, V) ).

constant(n, V) :-
    (   chance_of(82) -> one_of([0, 1, 1, 2, 2, 3, 3, 4, 5, 6, -1, -2], V)
    ;   one_of([1.0, 2.0, 2.0, 1.5, 0.5, 1r2, 4611686018427387904, 9223372036854775807,
                -9223372036854775808, 18446744073709551616, 3037000500], V)
    ).
constant(l, V) :-
    one_of([[], [1], [2, 1], [1, 2, 3], [3, 1, 2, 5], [2, 2, 2], [a, 1, b], [1.5, 0, -1], [[1], 2], [a],
            [4, 1, 3, 1, 5, 2]], V).
constant(b, V) :-
    one_of([nil, t(nil, 1, nil), t(t(nil, 1, nil), 2, nil), t(t(nil, 1, nil), 2, t(nil, 3, nil)),
            t(nil, a, t(t(nil, 5, nil), 2, nil))], V).
constant(t, V) :-
    (   chance_of(30) -> constant(n, V)
    ;   one_of([a, a, b, b, c, [], '[]', "a", 'X y', f(a), f(1), f(b), a-1, g(1, a, []), [a], 1.0,
               f(1.0), a-"a", [a|1r2], g(a, 1, 18446744073709551616)], V)
    ).

expression(K, D, E) :-
    (   ( D =:= 0 ; chance_of(35) ) -> known(n, K, E)
    ;   D1 is D-1, expression(K, D1, A), expression(K, D1, B),
        one_of([A+B, A+B, A+1, A-1, A-B, A*2, A*B, A mod 3, A//2, max(A, B), min(A, B), -A, abs(A),
                A mod B, A/B, B-A], E)
    ).

% A term of a type whose variables are all known.
value(n, K, V) :- known(n, K, V).
value(l, K, L) :-
    known(l, K, L0), known(t, K, V), known(t, K, W),
    one_of([L0, L0, [V|L0], [V|L0], [V], [V, W|L0], []], L).
value(b, K, T) :- known(b, K, A), known(b, K, B), known(t, K, V), one_of([A, t(A, V, B)], T).
value(t, K, T) :-
    known(t, K, V), known(t, K, W), known(t, K, U),
    one_of([V, V, V, f(V), V-W, [V|W], [V, W], g(V, f(W), U), V-V], T).

% A test looks at a variable if there is one.
test(K, G) :-
    of_type(K, n, Ns), of_type(K, t, Ts),
    (   Ns \== [], chance_of(55)
    ->  one_of(Ns, A), known(n, K, B),
        one_of([A > B, A < B, A =:= B, A >= B, A =\= B, A > 2, A =< 1, A =:= 0, A mod 2 =:= 0,
                A == B, A \= B, A @< B, A == 1.0, A =:= 1.0, A \== 2], G)
    ;   ( Ts == [] -> constant(t, V) ; one_of(Ts, V) ), known(t, K, W), value(t, K, T),
        one_of([V == W, V \== W, V @< W, V @>= W, V == a, V \== T, V \= T, V = T, integer(V), number(V),
                atom(V), atomic(V), compound(V), nonvar(V), var(V), var(V), V = [_|_], V = f(_),
                V \= f(_)], G)
    ).
opposite(A > B, A =< B) :- !.
opposite(A < B, A >= B) :- !.
opposite(A >= B, A < B) :- !.
opposite(A =:= B, A =\= B) :- !.
opposite(A == B, A \== B) :- !.
opposite(A @< B, A @>= B) :- !.
opposite(A, \+ A).

% goal(Ps, K0, K, G): a goal that gives new variables a value, or tests what is known. It may call one
% of the predicates Ps. Each is P-Types with in(Type) or out(Type) for every argument.
goal(Ps, K0, K, G) :-
    below(100, R),
    (   R < 22 -> K = [V-n|K0], expression(K0, 2, E), G = (V is E)
    ;   R < 34 -> one_of([l, t, t], T), K = [V-T|K0], value(T, K0, W), G = (V = W)
    ;   R < 40 -> K = [X-t, Y-t|K0], known(t, K0, W), one_of([f(X), X-Y, [X|Y]], P), G = (W = P)
    ;   R < 60 -> a_call(Ps, K0, K, G)
    ;   R < 78 -> one_of([n, n, l, t], T), K = [V-T|K0], choice(Ps, K0, T, V, G)
    ;   R < 88 -> K = K0, test(K0, G)
    ;   R < 91 -> K = K0, test(K0, A), G = (\+ A)
    ;   R < 93 -> K = K0, a_call(Ps, K0, _, A), G = (\+ A)
    ;   R < 95 -> a_call(Ps, K0, K, A), G = once(A)
    ;   other(Ps, K0, K, G)
    ).

% Goals of other kinds.
other(Ps, K0, K, G) :-
    a_call(Ps, K0, K1, A), value(t, K0, T), known(t, K0, W),
    one_of([m(T)-K0, m(T)-K0, findall(V, member(V, [T, 1, W]), L)-[L-l|K0], (A ; m(x))-K1,
            (A -> true ; m(no))-K1, catch(A, _, fail)-K1, !-K0, call(A)-K1, forall(A, m(W))-K0,
            member(X, [T, W])-[X-t|K0], (nb_setval(last, T), nb_getval(last, Y))-[Y-t|K0], throw(T)-K0,
            freeze(Z, m(Z))-[Z-t|K0], fail-K0], G-K).

% A variable that gets its value in every branch.
choice(Ps, K, T, V, (C -> A ; B)) :-
    ( chance_of(65) -> test(K, C) ; a_call(Ps, K, _, C) ), branch(Ps, K, T, V, A),
    ( chance_of(25) -> choice(Ps, K, T, V, B) ; branch(Ps, K, T, V, B) ).
branch(Ps, K, T, V, G) :-
    (   chance_of(4) -> one_of([fail, true, throw(V)], G)
    ;   chance_of(20), a_call(Ps, K, [W-T0|_], A), T0 == T -> G = (A, V = W)
    ;   T == n, chance_of(60) -> expression(K, 1, E), G = (V is E)
    ;   value(T, K, W), G = (V = W)
    ).

goals(0, _, K, K, []) :- !.
goals(N, Ps, K0, K, [G|Gs]) :- goal(Ps, K0, K1, G), M is N-1, goals(M, Ps, K1, K, Gs).

a_call([], K0, K, G) :- !, K = K0, test(K, G).
a_call(Ps, K0, K, G) :- one_of(Ps, P-Ts), arguments(Ts, K0, K0, K, As), G =.. [P|As].
arguments([], _, K, K, []).
arguments([in(T)|Ts], Kn, K0, K, [V|As]) :- known(T, Kn, V), arguments(Ts, Kn, K0, K, As).
arguments([out(T)|Ts], Kn, K0, K, [V|As]) :- arguments(Ts, Kn, [V-T|K0], K, As).

signature(P, P-Ts) :-
    one_of([n, n, n, l, l, l, l, b, t], T), below(3, I), below(20, R), types(I, [n, n, l, t], Is),
    ( R < 2 -> O = 0 ; R < 13 -> O = 1 ; O = 2 ), types(O, [n, n, l, l, t], Os),
    findall(in(A), member(A, [T|Is]), Ts1), findall(out(A), member(A, Os), Ts2), append(Ts1, Ts2, Ts0),
    ( chance_of(75) -> Ts = Ts0 ; mixed(Ts0, Ts) ).
types(N, Ts, As) :- length(As, N), maplist(one_of(Ts), As).
mixed([], []).
mixed([X|Xs], [Y|Ys]) :- one_of([X|Xs], Y), selectchk(Y, [X|Xs], Zs), mixed(Zs, Ys).

% The arguments of a clause's head. X stands for the first input, and K1 is what is known of it. The
% other inputs are new variables, and so are the outputs Os at first. Now and then an output counts as
% known before it has a value.
head([], _, _, K, K, [], []).
head([in(T)|Ts], X, K1, K0, K, [A|As], Os) :-
    ( K1 == done -> K2 = [A-T|K0] ; A = X, append(K1, K0, K2) ), head(Ts, X, done, K2, K, As, Os).
head([out(T)|Ts], X, K1, K0, K, [V|As], [V-T|Os]) :-
    ( chance_of(5) -> K2 = [V-t|K0] ; K2 = K0 ), head(Ts, X, K1, K2, K, As, Os).

% What the outputs get: a term in the head or at the end of the body, or only there (Where is body).
results(_, [], _, []).
results(Where, [V-T|Os], K, Gs) :-
    (   T == n, chance_of(40) -> expression(K, 2, E), Gs1 = [V is E]
    ;   value(T, K, W), placed(Where, V, W, Gs1)
    ),
    results(Where, Os, K, Gs0), append(Gs1, Gs0, Gs).
placed(head, V, W, []) :- chance_of(60), \+ ( sub_term(X, W), X == V ), !, V = W.
placed(_, V, W, [V = W]).

% The same with the outputs Rs of the predicate's own call.
combined(_, [], _, _, []).
combined(Where, [V-T|Os], [R-_|Rs], K, Gs) :-
    (   chance_of(20) -> results(Where, [V-T], K, Gs1)
    ;   T == n, chance_of(70)
    ->  known(n, K, N), one_of([R+1, R+N, N+R, R*2, max(R, N), R-N], E), Gs1 = [V is E]
    ;   made_of(T, R, K, W), placed(Where, V, W, Gs1)
    ),
    combined(Where, Os, Rs, K, Gs0), append(Gs1, Gs0, Gs).
made_of(n, R, _, R).
made_of(l, R, K, W) :- known(t, K, X), known(l, K, L), one_of([R, [X|R], [X|R], [X|L]], W).
made_of(b, R, K, W) :- known(t, K, X), known(b, K, B), one_of([R, t(R, X, B), t(B, X, R)], W).
made_of(t, R, K, W) :- known(t, K, X), one_of([R, f(R), X-R, R-X, g(X, R, a)], W).

% The end and the step of a recursion on a number, a list or a tree: the first input, what is known of
% it, a test, and for the step the goals before the calls and the first input of each.
end_of(n, X, K, G) :-
    one_of([0-[], 0-[], 0-[], N-[N =< 0], N-[N < 1], N-[N =:= 0], N-[N < 2]], X-G),
    ( X == 0 -> K = [] ; K = [N-n] ).
end_of(l, [], [], []).
end_of(b, nil, [], []).
step_of(n, N, [N-n], [N > 0], [M is E], [M]) :- one_of([N-1, N-1, N-1, N-1, N-2, N//2], E).
step_of(l, [X|Xs], [X-T, Xs-l], [], [], [Xs]) :- one_of([n, n, t], T).
step_of(b, t(L, X, R), [L-b, X-t, R-b], [], [], Ns) :- one_of([[L, R], [L, R], [L], [R]], Ns).

clause_of(P, As, Goals, (H :- B)) :- H =.. [P|As], append(Goals, Gs), joined(Gs, B).
kept(N, G, Gs) :- ( chance_of(N) -> Gs = G ; Gs = [] ).

clauses(P-Ts, Ps, Cs) :-
    memberchk(in(Type), Ts), below(100, R),
    (   ( Type == t ; R < 20 ) -> some(2, 4, a_case(P-Ts, Ps, Type), Cs0)
    ;   R < 35 -> branches(P-Ts, Ps, Type, C), Cs0 = [C]
    ;   Type == l, R < 50 -> searching(P-Ts, Ps, Cs0)
    ;   recursive(P-Ts, Ps, Type, Cs0)
    ),
    ( chance_of(6) -> reverse(Cs0, Cs1) ; Cs1 = Cs0 ),
    ( chance_of(8) -> a_case(P-Ts, Ps, Type, C1), append(Cs1, [C1], Cs) ; Cs = Cs1 ).

recursive(P-Ts, Ps, Type, [End|Steps]) :-
    end_of(Type, X, K0, G), head(Ts, X, K0, [], K, As, Os), results(head, Os, K, Gs),
    kept(95, G, Guard), kept(50, [!], Cut), clause_of(P, As, [Guard, Cut, Gs], End),
    ( Cut == [] -> Need = 92 ; Need = 40 ),
    (   Type == l, chance_of(15) -> last_two(P-Ts, C), Steps = [C|Steps0] ; Steps = Steps0 ),
    one_of([[no], [no], [cut, no], [one(Test), other(Test)]], Splits),
    maplist(step(P-Ts, Ps, Type, Need), Splits, Steps0).

% A list of one or two elements may have its own end.
last_two(P-Ts, C) :-
    one_of([[X]-[X-t], [X]-[X-n], [X, Y]-[X-t, Y-t]], L-K0), head(Ts, L, K0, [], K, As, Os),
    results(head, Os, K, Gs), kept(85, [!], Cut), clause_of(P, As, [Cut, Gs], C).

% Two steps differ by a test with a cut, or by a test and its opposite, which is made of the arguments
% and the test of the first step.
step(P-Ts, Ps, Type, Need, Split, C) :-
    step_of(Type, X, K1, G, Before, Nexts), head(Ts, X, K1, [], K0, As, Os), kept(Need, G, Guard),
    split(Split, K0, As, Test), again(head, P-Ts, Ps, Before, Nexts, K0, Os, Body),
    clause_of(P, As, [Guard, Test, Body], C).
split(no, _, _, []).
split(cut, K, _, [G|Cut]) :- test(K, G), kept(88, [!], Cut).
split(one(Bs-B), K, As, [A]) :- test(K, A), copy_term(As-A, Bs-B).
split(other(As-A), _, As, [B]) :- opposite(A, B).

% The body of a step: goals, the predicate's own calls, and the outputs.
again(Where, P-Ts, Ps, Before, Nexts, K0, Os, Body) :-
    below(2, N), goals(N, Ps, K0, K1, Gs0),
    (   chance_of(12) -> results(Where, Os, K1, Gs), append(Gs0, Gs, Body)
    ;   own_calls(Nexts, P-Ts, K1, K2, Calls, Rs), combined(Where, Os, Rs, K2, Gs),
        append([Before, Gs0, Calls, Gs], Body)
    ).
own_calls([], _, K, K, [], _).
own_calls([X|Xs], P-Ts, K0, K, [G|Gs], Rs) :-
    own_call(Ts, X, K0, K1, As, Rs), G =.. [P|As], own_calls(Xs, P-Ts, K1, K, Gs, _).

% The other inputs as they are or changed, and new variables as outputs.
own_call([], _, K, K, [], []).
own_call([in(T)|Ts], X, K0, K, [V|As], Rs) :-
    ( X == done -> value(T, K0, V) ; V = X ), own_call(Ts, done, K0, K, As, Rs).
own_call([out(T)|Ts], X, K0, K, [V|As], [V-T|Rs]) :- own_call(Ts, X, [V-T|K0], K, As, Rs).

% One clause for the end and the step.
branches(P-Ts, Ps, Type, C) :-
    head(Ts, V, [V-Type], [], K, As, Os), step_of(Type, X, K1, _, Before, Nexts), append(K1, K, K2),
    results(body, Os, K, Gs1), joined(Gs1, B1),
    again(body, P-Ts, Ps, Before, Nexts, K2, Os, Gs2),
    (   Type == n -> X = V, one_of([V =< 0, V < 1, V =:= 0], G), joined(Gs2, B2), B = (G -> B1 ; B2)
    ;   chance_of(50) -> joined(Gs2, B2), B = (V = X -> B2 ; B1)
    ;   end_of(Type, E, _, _), joined([V = X|Gs2], B2), B = (V == E -> B1 ; B2)
    ),
    clause_of(P, As, [[B]], C).

% The first element that passes a test, or each of them.
searching(P-Ts, Ps, Cs) :-
    one_of([n, t], T), head(Ts, [X|Xs], [X-T, Xs-l], [], K, As, Os), test(K, G),
    results(head, Os, K, Gs), kept(75, [G], Guard), kept(50, [!], Cut),
    clause_of(P, As, [Guard, Cut, Gs], C1),
    head(Ts, [_|Ys], [Ys-l], [], K1, Bs, Ps1), own_call(Ts, Ys, K1, _, Ds, Rs), G2 =.. [P|Ds],
    ( chance_of(85) -> maplist(same_output, Ps1, Rs), Gs2 = [] ; combined(head, Ps1, Rs, K1, Gs2) ),
    clause_of(P, Bs, [[G2|Gs2]], C2),
    ( chance_of(80) -> Cs1 = [C1, C2] ; Cs1 = [C2, C1] ),
    ( chance_of(25) -> a_case(P-Ts, Ps, l, C3), Cs = [C3|Cs1] ; Cs = Cs1 ).
same_output(V-_, V-_).

% One case of several: a pattern or a test, then a few goals.
a_case(P-Ts, Ps, Type, C) :-
    pattern(Type, X, K1), head(Ts, X, K1, [], K0, As, Os),
    test(K0, G), kept(45, [G], Guard), kept(60, [!], Cut),
    below(2, N), goals(N, Ps, K0, K, Gs0), results(head, Os, K, Gs1),
    clause_of(P, As, [Guard, Cut, Gs0, Gs1], C).
pattern(T, X, K) :-
    constant(T, C), constant(t, D), below(100, R),
    (   R < 35 -> K = [X-T]
    ;   R < 60 -> X = C, K = []
    ;   R < 70 -> X = D, K = []
    ;   one_of([f(Y)-[Y-t], [Y|Z]-[Y-t, Z-l], (Y-Z)-[Y-t, Z-t], [Y]-[Y-t], t(Z, Y, _)-[Z-b, Y-t]], X-K)
    ).

predicates([], _, [], []).
predicates([P|Ps], Before, [S|Ss], Cs) :-
    signature(P, S), ( chance_of(5) -> Known = [S|Before] ; Known = Before ),
    clauses(S, Known, Cs0), predicates(Ps, [S|Before], Ss, Cs1), append(Cs0, Cs1, Cs).

% The calls: one of each pattern of known arguments, with the values of an answer if there is one, then
% calls in other places, with these inputs or others.
calls(P-Ts, Gs) :-
    given(Ts, As0), copy_term(As0, As1), G0 =.. [P|As1], ignore(first_answer(200, G0)),
    maplist(value_or_constant, Ts, As1),
    findall(G-As, ( maplist(known_or_not, As1, As), G =.. [P|As] ), Gs0),
    findall(G, ( between(1, 10, _), another_call(P-Ts, As0, G) ), Gs1), append(Gs0, Gs1, Gs).

known_or_not(A, A).
known_or_not(_, _).
value_or_constant(T, V) :- ( var(V) -> arg(1, T, T0), constant(T0, V) ; true ).

given([], []).
given([in(T)|Ts], [V|As]) :-
    ( chance_of(8) -> constant(t, V0) ; constant(T, V0) ), ( chance_of(80) -> V = V0 ; hidden(V0, V) ),
    given(Ts, As).
given([out(_)|Ts], [_|As]) :- given(Ts, As).

% A part of an input has no value.
hidden([X|Xs], L) :- !, one_of([[_|Xs], [X|_], [X, _|Xs], [Y, Y|Xs]], L).
hidden(T, V) :- compound(T), !, functor(T, F, N), functor(V, F, N).
hidden(X, X).

another_call(P-Ts, As0, G) :-
    ( chance_of(40) -> copy_term(As0, As) ; given(Ts, As) ),
    outputs(Ts, As, Os), ( chance_of(12) -> tied(Ts, As, Os) ; true ),
    A =.. [P|As], append(Os, [_], Os1), one_of(Os1, O), constant(t, C), constant(n, N),
    one_of([A-As, A-As, (A -> true ; true)-As, (A -> R = yes ; R = no)-[R|As], once(A)-As, (\+ A)-As,
            (\+ A -> R = no ; R = yes)-R, (\+ \+ A)-As, (freeze(O, m(O)), A)-As, (dif(O, C), A)-As,
            (dif(O, N), A)-As, (freeze(O, O \== N), A)-As, (A, O \== N)-As, (A, m(O), fail ; true)-As,
            forall(A, m(As))-x, findall(As, A, L)-L, catch(A, _, true)-As, (A, A)-As, call(A)-As,
            (A, ! ; m(x))-As, (once(A), m(As), A)-As, (A *-> true ; m(no))-As, (O = N, A)-As], G).
outputs([], [], []).
outputs([out(_)|Ts], [V|As], [V|Os]) :- outputs(Ts, As, Os).
outputs([in(_)|Ts], [_|As], Os) :- outputs(Ts, As, Os).

% Two outputs are one variable, or an output stands in an input.
tied(_, _, [O, O]) :- chance_of(50), !.
tied(Ts, As, [O|_]) :- nth0(I, Ts, in(_)), nth0(I, As, [O|_]), !.
tied(_, _, _).

% Predicates that only look at their arguments. In the programs from number 100001 on, some clauses
% begin with a call of one. Its arguments can be unknown, known in part, or one variable twice.
looking([], _, []).
looking([P|Ps], Before, Cs) :-
    below(3, N0), N is N0+1, some(1, 2, look(P, N, Before), Cs1), looking(Ps, [P-N|Before], Cs2),
    append(Cs1, Cs2, Cs).
look(P, N, Before, C) :-
    length(As, N), looked_at(As, [], Vs), below(3, M), length(Gs, M), maplist(looks(Vs, Before), Gs),
    clause_of(P, As, [Gs], C).
looked_at([], Vs, Vs).
looked_at([A|As], Vs0, Vs) :-
    below(100, R), constant(t, C),
    (   R < 55 -> A = V, Vs1 = [V|Vs0]
    ;   R < 75 -> A = f(V), Vs1 = [V|Vs0]
    ;   R < 85, Vs0 = [_|_] -> one_of(Vs0, A), Vs1 = Vs0
    ;   R < 92 -> A = [V|_], Vs1 = [V|Vs0]
    ;   A = C, Vs1 = Vs0
    ),
    looked_at(As, Vs1, Vs).
looks(Vs, Before, G) :-
    constant(t, C), ( Vs = [_|_] -> one_of(Vs, X), one_of(Vs, Y) ; X = C, Y = C ),
    (   Before = [_|_], chance_of(25) -> look_call(Before, Vs, G)
    ;   one_of([nonvar(X), nonvar(X), var(X), X \= C, X \= C, X = C, X == C, X \== C, compound(X),
                atom(X), atomic(X), integer(X), X = Y, X == Y, X \= Y, X = f(_), X \= f(_), true,
                \+ X = C, \+ nonvar(X)], G)
    ).
look_call(Ls, Vs, G) :-
    one_of(Ls, P-N), length(As, N), maplist(half_known(Vs, U, V), As), A =.. [P|As],
    ( chance_of(25) -> G = (U = V, A) ; G = A ).
half_known(Vs, U, V, A) :-
    constant(t, C), ( Vs = [_|_] -> one_of(Vs, X) ; X = C ),
    one_of([_, _, U, V, U, V, X, X, f(X), f(_), f(U), [X|V], C, g(_)], A).
looks_first(Ls, (H :- B), C) :-
    ( chance_of(35) -> term_variables(H, Vs), look_call(Ls, Vs, G), C = (H :- G, B) ; C = (H :- B) ).
% Clauses without a cut. All but the first begin with a call that looks.
alternatives(Ls, P, S, [C|Cs]) :-
    signature(P, S), alternative(Ls, S, 0, C), some(1, 3, alternative(Ls, S, 100), Cs).
alternative(Ls, P-Ts, Looks, C) :-
    memberchk(in(Type), Ts), ( chance_of(75) -> K1 = [X-Type] ; pattern(Type, X, K1) ),
    head(Ts, X, K1, [], K, As, Os), test(K, T), kept(15, [T], Test),
    term_variables(As, Vs), look_call(Ls, Vs, L), kept(Looks, [L], Look),
    results(head, Os, K, Gs), clause_of(P, As, [Test, Look, Gs], C).
parts(Seed, Ss, Cs) :- Seed =< 100000, !, predicates([p_1, p_2, p_3, p_4], [], Ss, Cs).
parts(_, Ss, Cs) :-
    looking([s_1, s_2, s_3, s_4], [], Cs0),
    findall(P-N, ( member((H :- _), Cs0), functor(H, P, N) ), Ls),
    predicates([p_1, p_2], [], Ss1, Cs1), maplist(looks_first(Ls), Cs1, Cs2),
    maplist(alternatives(Ls), [p_3, p_4], Ss2, Cs3),
    append(Ss1, Ss2, Ss), append([Cs0, Cs2|Cs3], Cs).

program(Seed, Clauses, Goals) :-
    chance(Seed), parts(Seed, Ss, Cs), rules(Cs),
    findall(G, ( member(S, Ss), calls(S, Gs), member(G, Gs) ), Gs1),
    findall((q_1(I, V) :- G), nth1(I, Gs1, G-V), Cs1), append(Cs, Cs1, Clauses),
    findall(q_1(I, _), nth1(I, Gs1, _), Goals).
