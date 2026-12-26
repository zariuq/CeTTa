% Small complete programs, each with a result that is known beforehand.
:- use_module(laws).
:- use_module(library(aggregate)).
:- use_module(library(apply)).
:- use_module(library(assoc)).
:- use_module(library(dcg/basics)).
:- use_module(library(heaps)).
:- use_module(library(lists)).
:- use_module(library(pairs)).
:- use_module(library(solution_sequences)).
:- discontiguous law/3.
% Puzzles whose answers are read one after the other, or only the first of them

% Eight queens on a board, one in each row, none on the line of another
queens(N, Queens) :- numlist(1, N, Columns), placed(Columns, [], Queens).
placed([], Queens, Queens).
placed(Columns, Queens0, Queens) :-
    select(Column, Columns, Rest),
    \+ attacked(Column, 1, Queens0),
    placed(Rest, [Column|Queens0], Queens).
attacked(Column, Distance, [Queen|Queens]) :-
    (   Column =:= Queen + Distance
    ;   Column =:= Queen - Distance
    ;   Next is Distance + 1, attacked(Column, Next, Queens)
    ),
    !.
law(aggregate_all(count, queens(6, _), N), N, [4]).
law(once(queens(8, L)), L, [[4, 2, 7, 3, 6, 8, 5, 1]]).
law(aggregate_all(count, queens(7, _), N), N, [40]).
law(queens(3, L), L, []).

% Five houses in a row: who drinks water, and whose is the zebra?
next_to(A, B, L) :- ( nextto(A, B, L) ; nextto(B, A, L) ).
zebra(Water, Owner) :-
    Houses = [h(norwegian, _, _, _, _), h(_, _, _, milk, _)|_],
    Row = [H1, H2, H3, H4, H5], length(Houses0, 5), Houses0 = Row,
    H1 = h(norwegian, _, _, _, _), H3 = h(_, _, _, milk, _), nonvar(Houses),
    member(h(english, red, _, _, _), Row),
    member(h(spanish, _, dog, _, _), Row),
    member(h(_, green, _, coffee, _), Row),
    member(h(ukrainian, _, _, tea, _), Row),
    nextto(h(_, ivory, _, _, _), h(_, green, _, _, _), Row),
    member(h(_, _, snails, _, winstons), Row),
    member(h(_, yellow, _, _, kools), Row),
    next_to(h(_, _, _, _, chesterfields), h(_, _, fox, _, _), Row),
    next_to(h(_, _, _, _, kools), h(_, _, horse, _, _), Row),
    member(h(_, _, _, juice, luckies), Row),
    member(h(japanese, _, _, _, parliaments), Row),
    next_to(h(norwegian, _, _, _, _), h(_, blue, _, _, _), Row),
    member(h(Water, _, _, water, _), Row),
    member(h(Owner, _, zebra, _, _), Row),
    H2 \== H4, H4 \== H5.
law(findall(W-O, zebra(W, O), L), L, [[norwegian-japanese]]).

% Farmer, wolf, goat and cabbage cross a river. No state comes twice.
crossing(Path) :- crossed(state(west, west, west, west), [state(west, west, west, west)], Path).
crossed(state(east, east, east, east), Path, Path) :- !.
crossed(State, Seen, Path) :-
    crossing(State, Next),
    \+ ( eaten(Next), ! ),
    \+ memberchk(Next, Seen),
    crossed(Next, [Next|Seen], Path).
crossing(state(F, W, G, C), Next) :-
    other_side(F, O),
    (   F = W, Next = state(O, O, G, C)
    ;   F = G, Next = state(O, W, O, C)
    ;   F = C, Next = state(O, W, G, O)
    ;   Next = state(O, W, G, C)
    ).
other_side(east, west).
other_side(west, east).
eaten(state(F, W, G, _)) :- F \== G, W == G.
eaten(state(F, _, G, C)) :- F \== G, G == C.
law(( findall(N, ( crossing(P), length(P, N) ), L), msort(L, M) ), M, [[8, 8]]).

% Ways to pay an amount with coins
ways(0, _, 1) :- !.
ways(Amount, Coins, 0) :- ( Amount < 0 ; Coins == [] ), !.
ways(Amount, [Coin|Coins], N) :-
    ways(Amount, Coins, N1),
    Less is Amount - Coin,
    ways(Less, [Coin|Coins], N2),
    N is N1 + N2.
law(ways(100, [50, 25, 10, 5, 1], N), N, [292]).
law(aggregate_all(count, ( member(A, [0, 1, 2, 3, 4]), X is A * 25, Y is 100 - X, 0 is Y mod 10 ),
    N), N, [3]).

% Three numbers from an endless supply, read until there are enough
natural(1).
natural(N) :- natural(M), N is M + 1.
triple(A-B-C) :- natural(C), between(1, C, B), between(1, B, A), C * C =:= A * A + B * B.
law(findall(T, limit(3, triple(T)), L), L, [[3-4-5, 6-8-10, 5-12-13]]).
law(( triple(A-_-C), C > 20, ! ), A-C, [15-25]).
law(findall(T, call_nth(triple(T), 4), L), L, [[9-12-15]]).
law(( findall(N, ( natural(N), ( N > 5 -> ! ; true ) ), L) ), L, [[1, 2, 3, 4, 5, 6]]).
law(( once(( natural(N), N mod 7 =:= 3, N mod 5 =:= 1 )) ), N, [31]).

% A magic square: the first answer and how many there are
magic([A, B, C, D, E, F, G, H, I]) :-
    Digits = [1, 2, 3, 4, 5, 6, 7, 8, 9],
    select(A, Digits, D1), select(B, D1, D2), C is 15 - A - B, selectchk(C, D2, D3),
    select(D, D3, D4), G is 15 - A - D, selectchk(G, D4, D5),
    E is 15 - C - G, selectchk(E, D5, D6), F is 15 - D - E, selectchk(F, D6, D7),
    H is 15 - B - E, selectchk(H, D7, [I]), 15 =:= G + H + I, 15 =:= A + E + I.
law(( findall(M, magic(M), Ms), length(Ms, N), Ms = [F|_] ), N-F, [8-[2, 7, 6, 9, 5, 1, 4, 3, 8]]).

% Every order of a list, and those in which no element keeps its place
derangement(L, P) :- permutation(L, P), \+ ( nth0(I, L, X), nth0(I, P, X) ).
law(( numlist(1, 5, L), aggregate_all(count, permutation(L, _), N),
     aggregate_all(count, derangement(L, _), M) ), N-M, [120-44]).
law(( numlist(1, 5, L), once(derangement(L, P)) ), P, [[2, 1, 4, 5, 3]]).
% Interpreters, whose conditions and cuts decide what is run

% Expressions with blanks, brackets, signs and the usual priorities. A mistake is reported
% with the text that is left.
calculated(Text, Value) :-
    string_codes(Text, Codes),
    (   phrase(sum_of(Value0), Codes, Rest)
    ->  phrase(blanks, Rest, Left),
        (   Left == [] -> Value = Value0 ; string_codes(After, Left), Value = left(After)   )
    ;   Value = nothing
    ).
sum_of(Value) --> product_of(First), sum_from(First, Value).
sum_from(Before, Value) -->
    blanks, [Sign], { memberchk(Sign, `+-`) }, !,
    product_of(Next),
    { Sign == 0'+ -> Now is Before + Next ; Now is Before - Next },
    sum_from(Now, Value).
sum_from(Value, Value) --> [].
product_of(Value) --> factor(First), product_from(First, Value).
product_from(Before, Value) -->
    blanks, `*`, !, factor(Next), { Now is Before * Next }, product_from(Now, Value).
product_from(Before, Value) -->
    blanks, `/`, !, factor(Next), { Now is Before rdiv Next }, product_from(Now, Value).
product_from(Value, Value) --> [].
factor(Value) --> blanks, `(`, !, sum_of(Value), blanks, `)`.
factor(Value) --> blanks, `-`, !, factor(Positive), { Value is -Positive }.
factor(Value) --> blanks, number(Value).
law(( member(T, ["1 + 2 * 3", "(1 + 2) * 3", "10 - 4 - 3", "2 * (3 + 4) * -5", "7 / 2", "8 / 4 / 2",
     " - ( 1 - 3 ) ", "1 + ", "", "3 4", "((2))", "(2", "1 + 2 )"]), calculated(T, V) ), T-V,
    ["1 + 2 * 3"-7, "(1 + 2) * 3"-9, "10 - 4 - 3"-3, "2 * (3 + 4) * -5"- -70, "7 / 2"-7r2,
     "8 / 4 / 2"-1, " - ( 1 - 3 ) "-2, "1 + "-nothing, ""-nothing, "3 4"-left("4"), "((2))"-2,
     "(2"-nothing, "1 + 2 )"-left(")")]).

% A stack machine: a program is a list of instructions, a loop repeats until the top is 0.
run_stack([], Stack, Stack).
run_stack([Instruction|Program], Stack0, Stack) :-
    (   step(Instruction, Stack0, Stack1)
    ->  true
    ;   throw(stuck(Instruction, Stack0))
    ),
    run_stack(Program, Stack1, Stack).
step(N, Stack, [N|Stack]) :- integer(N), !.
step(add, [B, A|S], [C|S]) :- !, C is A + B.
step(mul, [B, A|S], [C|S]) :- !, C is A * B.
step(sub, [B, A|S], [C|S]) :- !, C is A - B.
step(dup, [A|S], [A, A|S]) :- !.
step(swap, [A, B|S], [B, A|S]) :- !.
step(over, [A, B|S], [B, A, B|S]) :- !.
step(drop, [_|S], S) :- !.
step(loop(Body), Stack0, Stack) :-
    !,
    (   Stack0 = [Top|_], Top =\= 0
    ->  run_stack(Body, Stack0, Stack1),
        step(loop(Body), Stack1, Stack)
    ;   Stack = Stack0
    ).
% The factorial of the number below 1
factorial_of(N, F) :-
    run_stack([1, N, loop([swap, over, mul, swap, 1, sub])], [], [0, F|_]).
law(( member(N, [0, 1, 5, 20]), factorial_of(N, F) ), N-F, [0-1, 1-1, 5-120, 20-2432902008176640000]).
law(catch(run_stack([1, 2, add, add], [], S), Ball, true), Ball-S, [stuck(add, [3])-_]).

% Prolog in Prolog over clauses of its own. What stands before a cut has one answer,
% and the clauses after it are not tried.
:- op(1150, xfx, <==).
:- discontiguous (<==)/2.
first_two(X, [X|_]) <== true.
first_two(X, [_, X|_]) <== true.
member_of(X, [X|_]) <== true.
member_of(X, [_|T]) <== member_of(X, T).
either(X, L) <== ( member_of(X, L), 2 < X -> true ; X = none ).
until(X, L) <== member_of(X, L), X > 1, !, member_of(Y, [1, 2]), Y =< X.
until(none, _) <== true.
largest([X], X) <== !.
largest([X|Xs], M) <== largest(Xs, N), ( X > N -> M = X ; M = N ).
absent(X, L) <== \+ member_of(X, L).
solved(true) :- !.
solved(( A, B )) :- !, solved(A), solved(B).
solved(( C -> A ; B )) :- !, ( solved(C) -> solved(A) ; solved(B) ).
solved(( A ; B )) :- !, ( solved(A) ; solved(B) ).
solved(\+ A) :- !, \+ solved(A).
solved(A) :- predicate_property(A, built_in), !, call(A).
solved(Goal) :- findall(Goal-Body, ( Goal <== Body ), Clauses), tried(Clauses, Goal).
tried([Goal0-Body|Clauses], Goal) :-
    (   cut_in(Body, Before, After)
    ->  ( Goal0 = Goal, solved(Before) -> solved(After) ; tried(Clauses, Goal) )
    ;   ( Goal0 = Goal, solved(Body) ; tried(Clauses, Goal) )
    ).
cut_in(!, true, true).
cut_in(( A, B ), Before, After) :-
    ( A == ! -> Before = true, After = B ; cut_in(B, Before0, After), Before = ( A, Before0 ) ).
law(solved(first_two(X, [a, b, c])), X, [a, b]).
law(( member(L, [[1, 2, 3, 4], [1, 2]]), solved(either(X, L)) ), X, [3, none]).
law(( member(L, [[1, 2, 3, 4], [1, 0]]), solved(until(X, L)) ), X, [2, 2, none]).
law(solved(largest([3, 9, 2, 9, 4], M)), M, [9]).
law(( member(X, [1, 9]), ( solved(absent(X, [1, 2])) -> A = yes ; A = no ) ), X-A, [1-no, 9-yes]).

% Types of terms with functions, by unification. let gives a name a type for each use.
type_of(Term, Type) :- typed(Term, [], Type0), \+ cyclic_term(Type0), copy_term(Type0, Type).
typed(N, _, int) :- integer(N), !.
typed(X, Names, Type) :-
    atom(X), !,
    memberchk(X-Scheme, Names),
    ( Scheme = every(T, Fixed) -> copy_term(T-Fixed, Type-Fixed) ; Scheme = one(Type) ).
typed(X -> Body, Names, (A -> B)) :- !, typed(Body, [X-one(A)|Names], B).
typed(F * X, Names, B) :- !, typed(F, Names, A -> B), typed(X, Names, A).
typed(let(X, Value, Body), Names, B) :-
    !,
    typed(Value, Names, A),
    pairs_values(Names, Fixed),
    typed(Body, [X-every(A, Fixed)|Names], B).
typed(( A, B ), Names, pair(S, T)) :- typed(A, Names, S), typed(B, Names, T).
law(( member(T, [7, (x -> x), (f -> x -> f * (f * x)), (f -> g -> x -> f * (g * x)),
     let(id, (x -> x), (id * 3, id * id)), (y -> let(k, (x -> y), (k * 1, k * k))), (x -> x * x),
     (3 * 4), (x -> y)]), ( type_of(T, Type) -> term_variables(Type, Vs),
     append(Vs, _, [a, b, c]) ; Type = none ) ), Type,
    [int, (a->a), ((a->a)->a->a), ((a->b)->(c->a)->c->b), pair(int, (a->a)), (a->pair(a, a)), none,
     none, none]).
% Programs that write down what they have found, while they look

:- dynamic([known/2, seen/1, event/2, happened/1, fact/1, item/1, step/1, cell/2, link/2, kept/2]).

% Every number of the sequence is computed once.
sequence(N, F) :- known(N, F), !.
sequence(N, N) :- N < 2, !.
sequence(N, F) :-
    A is N - 1, B is N - 2,
    sequence(A, FA), sequence(B, FB), F is FA + FB,
    asserta(known(N, F)).
law(( retractall(known(_, _)), sequence(100, F), aggregate_all(count, known(_, _), N),
     once(known(X, _)) ), F-N-X, [354224848179261915075-99-100]).

% The way out of a maze, by width: a place is entered once.
maze(["#########",
      "#s..#...#",
      "#.#.#.#.#",
      "#.#...#e#",
      "#########"]).
place(Kind, X, Y) :-
    maze(Lines), nth1(Y, Lines, Line), sub_string(Line, Before, 1, _, Kind), X is Before + 1.
beside(X, Y, X1, Y) :- ( X1 is X + 1 ; X1 is X - 1 ).
beside(X, Y, X, Y1) :- ( Y1 is Y + 1 ; Y1 is Y - 1 ).
shortest(Length) :-
    retractall(seen(_)),
    place("s", X, Y), assertz(seen(X/Y)),
    widened([X/Y], 0, Length).
widened(Border, Length, Length) :- member(X/Y, Border), place("e", X, Y), !.
widened(Border, Length0, Length) :-
    findall(X1/Y1,
            ( member(X/Y, Border), beside(X, Y, X1, Y1), place(Kind, X1, Y1), Kind \== "#",
              \+ seen(X1/Y1), assertz(seen(X1/Y1)) ),
            Next),
    Next = [_|_],
    Length1 is Length0 + 1,
    widened(Next, Length1, Length).
law(( shortest(L), aggregate_all(count, seen(_), N) ), L-N, [12-15]).

% The shortest ways of a graph with lengths, by a heap of what is reached
way(s, t, 10). way(s, y, 5). way(t, x, 1). way(t, y, 2). way(y, t, 3).
way(y, x, 9). way(y, z, 2). way(x, z, 4). way(z, x, 6). way(z, s, 7).
distances(From, Distances) :-
    singleton_heap(Heap, 0, From),
    settled(Heap, [], Distances).
settled(Heap, Known, Distances) :-
    (   get_from_heap(Heap, D, Node, Heap1)
    ->  (   memberchk(Node-_, Known)
        ->  settled(Heap1, Known, Distances)
        ;   findall(E-Next, ( way(Node, Next, Length), E is D + Length ), Reached),
            foldl([E-Next, H0, H]>>add_to_heap(H0, E, Next, H), Reached, Heap1, Heap2),
            settled(Heap2, [Node-D|Known], Distances)
        )
    ;   msort(Known, Distances)
    ).
law(( member(From, [s, x]), distances(From, L) ), L,
    [[s-0, t-8, x-9, y-5, z-7], [s-11, t-19, x-0, y-16, z-4]]).

% Things that happen at a time and make others happen
simulated(Until, Log) :-
    retractall(event(_, _)), retractall(happened(_)),
    assertz(event(0, start)),
    all_events(Until),
    findall(T-E, happened(T-E), Log).
all_events(Until) :-
    (   aggregate_all(min(T), event(T, _), Time), Time =< Until
    ->  forall(retract(event(Time, Event)),
               ( assertz(happened(Time-Event)), consequences(Event, Time) )),
        all_events(Until)
    ;   true
    ).
consequences(start, T) :- !, T1 is T + 2, assertz(event(T1, a(1))), T2 is T + 3, assertz(event(T2, b)).
consequences(a(N), T) :- N < 4, !, T1 is T + 2, N1 is N + 1, assertz(event(T1, a(N1))).
consequences(b, T) :- T1 is T + 3, assertz(event(T1, b)), assertz(event(T, c)), !.
consequences(_, _).
law(( simulated(9, Log), aggregate_all(count, event(_, _), Left) ), Log-Left,
    [[0-start, 2-a(1), 3-b, 3-c, 4-a(2), 6-b, 6-a(3), 6-c, 8-a(4), 9-b, 9-c]-1]).

% Rules are used until nothing new comes. The facts grow while they are looked through.
follows(ancestor(X, Y), [parent(X, Y)]).
follows(ancestor(X, Z), [parent(X, Y), ancestor(Y, Z)]).
follows(same(X, Y), [parent(P, X), parent(P, Y)]).
follows(same(X, Y), [parent(P, X), same(P, Q), parent(Q, Y)]).
closed(Rounds) :-
    retractall(fact(_)),
    forall(member(X-Y, [a-b, a-c, b-d, c-e, d-f, e-g]), assertz(fact(parent(X, Y)))),
    closed(1, Rounds).
closed(N, Rounds) :-
    aggregate_all(count, fact(_), Before),
    forall(( follows(Head, Body), all_hold(Body), \+ ( fact(Known), Known == Head ) ),
           assertz(fact(Head))),
    aggregate_all(count, fact(_), After),
    ( After =:= Before -> Rounds = N ; N1 is N + 1, closed(N1, Rounds) ).
all_hold([]).
all_hold([G|Gs]) :- fact(G), all_hold(Gs).
law(( closed(_), aggregate_all(count, fact(ancestor(_, _)), A), findall(X, fact(same(f, X)), L),
     aggregate_all(count, fact(same(_, _)), S) ), A-L-S, [12-[f, g]-12]).

% What is added after a call has begun is not seen by it, what is taken away still is.
grown(L) :-
    retractall(item(_)), assertz(item(1)),
    forall(( item(N), N < 5 ), ( M is N + 1, assertz(item(M)) )),
    findall(N, item(N), L).
law(grown(L), L, [[1, 2]]).
law(( grown(_), forall(repeat_until(( item(N), N < 5, M is N + 1, \+ item(M) )), assertz(item(M))),
     findall(X, item(X), L) ), L, [[1, 2, 3, 4, 5]]).
repeat_until(Goal) :- repeat, ( call(Goal) -> true ; !, fail ).
law(( retractall(item(_)), forall(member(X, [1, 2, 3, 4]), assertz(item(X))),
     findall(X, ( item(X), Y is X + 1, retractall(item(Y)) ), L), findall(X, item(X), Rest) ), L-Rest,
    [[1, 2, 3, 4]-[1]]).
renewed(Answers) :-
    retractall(step(_)),
    assertz((step(1) :- assertz(step(2)))),
    assertz((step(X) :- retract((step(1) :- _)), X = gone)),
    assertz(step(9)),
    findall(A, ( member(_, [1, 2, 3]), findall(X, catch(step(X), _, fail), A) ), Answers).
law(renewed(L), L, [[[1, gone, gone, 9], [9, 2], [9, 2]]]).

% Generations of cells: a cell lives on with two or three others beside it, and three make a new one.
born(Shape) :- retractall(cell(_, _)), forall(member(X/Y, Shape), assertz(cell(X, Y))).
around(X, Y, X1, Y1) :-
    member(DX, [-1, 0, 1]), member(DY, [-1, 0, 1]), \+ ( DX == 0, DY == 0 ),
    X1 is X + DX, Y1 is Y + DY.
generation :-
    findall(X/Y, ( cell(X0, Y0), around(X0, Y0, X, Y) ), Near0), msort(Near0, Near),
    findall(X/Y, ( counted(Near, X/Y, N), ( N =:= 3 -> true ; N =:= 2, cell(X, Y) ) ), Next),
    born(Next).
counted([X|Xs], Y, N) :- counted(Xs, X, 1, Y, N).
counted([X|Xs], X0, N0, Y, N) :- X == X0, !, N1 is N0 + 1, counted(Xs, X0, N1, Y, N).
counted(_, X, N, X, N).
counted([X|Xs], _, _, Y, N) :- counted(Xs, X, 1, Y, N).
law(( born([2/1, 3/2, 1/3, 2/3, 3/3]), forall(between(1, 40, _), generation),
     findall(X/Y, cell(X, Y), L0), sort(L0, L) ), L, [[11/13, 12/11, 12/13, 13/12, 13/13]]).
law(( born([1/1, 2/1, 3/1]), generation, findall(X/Y, cell(X, Y), L0), sort(L0, L), generation,
     findall(X/Y, cell(X, Y), M0), sort(M0, M) ), L-M, [[2/0, 2/1, 2/2]-[1/1, 2/1, 3/1]]).

% The least used of three is forgotten.
remembered(Key, Value) :-
    (   retract(kept(Key, Value0))
    ->  Value = old(Value0), assertz(kept(Key, Value0))
    ;   Value = new, Square is Key * Key, assertz(kept(Key, Square)),
        ( aggregate_all(count, kept(_, _), N), N > 3 -> retract(kept(_, _)) ; true )
    ), !.
law(( retractall(kept(_, _)), findall(V, ( member(K, [1, 2, 3, 1, 4, 2, 1, 3]), remembered(K, V) ), L),
     findall(K, kept(K, _), Ks) ), L-Ks, [[new, new, new, old(1), new, new, old(1), new]-[2, 1, 3]]).

% Sets that are joined
top_of(X, Top) :- ( link(X, Y) -> top_of(Y, Top) ; Top = X ).
joined(X, Y) :- top_of(X, A), top_of(Y, B), ( A == B -> fail ; assertz(link(A, B)) ).
law(( retractall(link(_, _)), findall(X-Y, ( member(X-Y, [1-2, 3-4, 2-1, 4-5, 2-5, 1-3, 6-7]),
     joined(X, Y) ), Tree), setof(T, X^( between(1, 7, X), top_of(X, T) ), Tops) ), Tree-Tops,
    [[1-2, 3-4, 4-5, 2-5, 6-7]-[5, 7]]).
% Terms that are rewritten, and texts

:- op(700, xfx, =>>).
% Derivatives, made small by rules that are used until none fits
derived(X, X, 1) :- !.
derived(C, _, 0) :- atomic(C), !.
derived(U + V, X, DU + DV) :- derived(U, X, DU), derived(V, X, DV).
derived(U - V, X, DU - DV) :- derived(U, X, DU), derived(V, X, DV).
derived(U * V, X, U * DV + V * DU) :- derived(U, X, DU), derived(V, X, DV).
derived(U ^ N, X, N * U ^ M * DU) :- integer(N), M is N - 1, derived(U, X, DU).
derived(sin(U), X, cos(U) * DU) :- derived(U, X, DU).
derived(cos(U), X, -(sin(U)) * DU) :- derived(U, X, DU).
derived(exp(U), X, exp(U) * DU) :- derived(U, X, DU).
0 + A =>> A.
A + 0 =>> A.
A - 0 =>> A.
A * B =>> 0 :- ( A == 0 ; B == 0 ), !.
1 * A =>> A.
A * 1 =>> A.
_ ^ 0 =>> 1.
A ^ 1 =>> A.
A + B =>> C :- number(A), number(B), C is A + B.
A * B =>> C :- number(A), number(B), C is A * B.
A * B =>> B * A :- number(B), \+ number(A).
A * (B * C) =>> D * C :- number(A), number(B), D is A * B.
A + B =>> 2 * A :- A == B.
small(Term, Small) :-
    Term =.. [F|Args], maplist(small, Args, Args1), Term1 =.. [F|Args1],
    ( Term1 =>> Term2 -> small(Term2, Small) ; Small = Term1 ).
law(( member(F, [x^3 + 2*x, sin(x)*x, (x + 1)*(x - 1), exp(2*x), 5, y, cos(x^2)]), derived(F, x, D),
     small(D, S) ), S, [3*x^2+2, sin(x)+x*cos(x), x+1+(x-1), 2*exp(2*x), 0, 0, -sin(x^2)*(2*x)]).

% Truth of formulas. What one value of a name makes false is tried with the other value.
satisfied(Clauses, Values) :- satisfied(Clauses, [], Values0), sort(Values0, Values).
satisfied([], Values, Values) :- !.
satisfied(Clauses, Values0, Values) :-
    \+ memberchk([], Clauses),
    (   member([Literal], Clauses)
    ->  true
    ;   Clauses = [[Literal0|_]|_], atom_of(Literal0, Atom), ( Literal = Atom ; Literal = -Atom )
    ),
    assumed(Clauses, Literal, Clauses1),
    satisfied(Clauses1, [Literal|Values0], Values).
atom_of(-A, A) :- !.
atom_of(A, A).
opposite(-A, A) :- !.
opposite(A, -A).
assumed(Clauses, Literal, Clauses1) :-
    opposite(Literal, Opposite),
    findall(Rest,
            ( member(Clause, Clauses), \+ memberchk(Literal, Clause),
              subtract(Clause, [Opposite], Rest) ),
            Clauses1).
% N birds in N - 1 holes, no two in one
birds(N, Clauses) :-
    M is N - 1,
    findall(C, ( between(1, N, B), findall(in(B, H), between(1, M, H), C) ), Some),
    findall([-in(B, H), -in(C, H)],
            ( between(1, M, H), between(1, N, B), B1 is B + 1, between(B1, N, C) ),
            Apart),
    append(Some, Apart, Clauses).
law(satisfied([[a, b], [-a, c], [-c, -b], [b, c]], V), V, [[a, c, -b], [b, -a, -c]]).
law(( member(N, [2, 3, 4]), birds(N, Cs), ( satisfied(Cs, _) -> A = yes ; A = no ) ), N-A,
    [2-no, 3-no, 4-no]).

% Words are put into lines of a given width.
lines(Width, Text, Lines) :-
    split_string(Text, " \n", " \n", Words0), exclude(==(""), Words0, Words),
    lines_of(Words, Width, Lines).
lines_of([], _, []).
lines_of([Word|Words], Width, [Line|Lines]) :-
    string_length(Word, Used),
    line_from(Words, Used, Width, Rest, Taken),
    atomics_to_string([Word|Taken], ' ', Line),
    lines_of(Rest, Width, Lines).
line_from([Word|Words], Used, Width, Rest, [Word|Taken]) :-
    string_length(Word, Length), Used1 is Used + 1 + Length, Used1 =< Width, !,
    line_from(Words, Used1, Width, Rest, Taken).
line_from(Rest, _, _, Rest, []).
atomics_to_string(Parts, Between, Text) :-
    atomic_list_concat(Parts, Between, Atom), atom_string(Atom, Text).
law(lines(16, "the quick brown fox  jumps over\nthe lazy dog extraordinarily well", L), L,
    [["the quick brown", "fox jumps over", "the lazy dog", "extraordinarily", "well"]]).

% The first thing that is no word, number or sign ends the reading, by a throw through all levels.
words_of(Text, Words) :-
    string_codes(Text, Codes),
    catch(phrase(words_of(Words), Codes), unknown(Char, Before),
          ( length(Before, N), Words = stopped(Char, N) )).
words_of(Words) -->
    blanks,
    (   \+ [_] -> { Words = [] }
    ;   word_of(Word) -> { Words = [Word|Words1] }, words_of(Words1)
    ;   [Code], remains(Rest) -> { char_code(Char, Code), throw(unknown(Char, Rest)) }
    ).
word_of(number(N)) --> digits([D|Ds]), !, { number_codes(N, [D|Ds]) }.
word_of(name(A)) --> letter(C), !, letters(Cs), { atom_codes(A, [C|Cs]) }.
word_of(sign(A)) -->
    [C], { memberchk(C, `+-*/()=<>`) },
    ( { C == 0'< }, `=` -> { A = '=<' } ; { char_code(A, C) } ).
letter(C) --> [C], { code_type(C, csym) }.
letters([C|Cs]) --> letter(C), !, letters(Cs).
letters([]) --> [].
remains(Rest, Rest, _).
law(( member(T, ["x1 = (y+12)*3", "a<=b < c", "", "12abc", "a + $b * c", "é2"]), words_of(T, W) ), W,
    [[name(x1), sign(=), sign('('), name(y), sign(+), number(12), sign(')'), sign(*), number(3)],
     [name(a), sign(=<), name(b), sign(<), name(c)], [], [number(12), name(abc)], stopped($, 5),
     stopped(é, 1)]).

% Numbers as the Romans wrote them, both ways
roman([1000-"M", 900-"CM", 500-"D", 400-"CD", 100-"C", 90-"XC", 50-"L", 40-"XL", 10-"X", 9-"IX",
       5-"V", 4-"IV", 1-"I"]).
in_roman(N, Text) :- roman(Signs), in_roman(N, Signs, Parts), atomics_to_string(Parts, '', Text).
in_roman(0, _, []) :- !.
in_roman(N, [V-S|Signs], Parts) :-
    (   N >= V
    ->  N1 is N - V, Parts = [S|Parts1], in_roman(N1, [V-S|Signs], Parts1)
    ;   in_roman(N, Signs, Parts)
    ).
from_roman("", 0) :- !.
from_roman(Text, N) :-
    roman(Signs), member(V-S, Signs), string_concat(S, Rest, Text), !,
    from_roman(Rest, N1), N is V + N1.
law(( member(N, [1, 4, 1994, 2025, 3999]), in_roman(N, T), from_roman(T, M) ), T-M,
    ["I"-1, "IV"-4, "MCMXCIV"-1994, "MMXXV"-2025, "MMMCMXCIX"-3999]).
law(( findall(N, ( between(1, 300, N), in_roman(N, T), \+ from_roman(T, N) ), Wrong),
     aggregate_all(max(L, N-T), ( between(1, 300, N), in_roman(N, T), string_length(T, L) ),
     Longest) ), Wrong-Longest, [[]-max(10, 288-"CCLXXXVIII")]).

% How far two words are from each other, one row of the table after another
distance(A, B, D) :-
    atom_chars(A, As), atom_chars(B, Bs), length(As, N), numlist(0, N, Row),
    foldl(next_row(As), Bs, Row, Last), last(Last, D).
next_row(As, B, [Left|Row], [Down|Next]) :- Down is Left + 1, cells(As, B, Left, Row, Down, Next).
cells([], _, _, [], _, []).
cells([A|As], B, Corner, [Up|Row], Left, [Cell|Cells]) :-
    ( A == B -> Cell = Corner ; Cell is min(Corner, min(Up, Left)) + 1 ),
    cells(As, B, Up, Row, Cell, Cells).
law(( member(A-B, [kitten-sitting, saturday-sunday, abc-abc, ''-abc, intention-execution]),
     distance(A, B, D) ), D, [3, 3, 0, 3, 5]).

% The longest part of two texts that is in both in the same order, with answers kept as they are found
common(A, B, Text) :-
    atom_chars(A, As), atom_chars(B, Bs), empty_assoc(T0),
    common(As, Bs, Chars, T0, _), atomics_to_string(Chars, '', Text).
common(As, Bs, Cs, T, T) :- length(As, N), length(Bs, M), get_assoc(N/M, T, Known), !, Cs = Known.
common(As, Bs, Cs, T0, T) :-
    (   ( As == [] ; Bs == [] ) -> Cs = [], T1 = T0
    ;   As = [X|As1], Bs = [X|Bs1] -> common(As1, Bs1, Cs1, T0, T1), Cs = [X|Cs1]
    ;   As = [_|As1], Bs = [_|Bs1],
        common(As1, Bs, C1, T0, T2), common(As, Bs1, C2, T2, T1),
        length(C1, L1), length(C2, L2), ( L1 >= L2 -> Cs = C1 ; Cs = C2 )
    ),
    length(As, N), length(Bs, M), put_assoc(N/M, T1, Cs, T).
law(common(agcatgacgtcagattaca, gactgacatcgagatacat, T), T, ["gatgactcagataca"]).
% Answers that are read before the end, and lists that grow when they are looked at

% How often the generator was asked is what a program can see.
asked(N) :- nb_getval(asked, N0), N is N0 + 1, nb_setval(asked, N).
number_from(N, N) :- asked(_).
number_from(N0, N) :- N1 is N0 + 1, number_from(N1, N).
questions(Goal, Asked) :- nb_setval(asked, 0), ignore(Goal), nb_getval(asked, Asked).
law(( questions(( number_from(1, X), X * X > 50, ! ), A) ), A, [8]).
law(( questions(once(( number_from(1, X), X mod 7 =:= 0, X mod 5 =:= 0 )), A) ), A, [35]).
law(( questions(findall(X, limit(4, number_from(1, X)), L), A) ), A-L, [4-[1, 2, 3, 4]]).
law(( questions(( call_nth(number_from(10, X), 3), Y = X ), A) ), A-Y, [3-12]).
law(( questions(forall(number_from(1, X), X < 6), A) ), A, [6]).
law(( questions(( \+ ( number_from(1, X), X > 8 ) ; Y = found ), A) ), A-Y, [9-found]).
law(( questions(catch(aggregate_all(sum(Y),
     ( number_from(1, X), ( X > 5 -> throw(enough(X)) ; Y = X ) ), _), enough(Z), true), A) ), A-Z,
    [6-6]).
law(( questions(findall(X-Y, ( member(X, [2, 3, 4]), ( number_from(1, Y), Y * Y >= X -> true ) ), L),
     A) ), A-L, [6-[2-2, 3-2, 4-2]]).
law(( questions(findnsols(3, X, ( number_from(1, X), ( X =:= 5 -> !, fail ; true ) ), L), A) ), A-L,
    [3-[1, 2, 3]]).

% The numbers whose only factors are 2, 3 and 5, in their order. A tail is made when it is looked at.
factors_only(L) :-
    L = [1|T],
    freeze(T, ( times(L, 2, L2), times(L, 3, L3), times(L, 5, L5),
                merged(L2, L3, L23), merged(L23, L5, T) )).
times(L, N, Ms) :- freeze(Ms, ( L = [X|Xs], M is X * N, Ms = [M|Ms1], times(Xs, N, Ms1) )).
merged(As, Bs, Cs) :- freeze(Cs, ( As = [A|As1], Bs = [B|Bs1], merged(A, As1, B, Bs1, Cs) )).
merged(A, As, B, Bs, [C|Cs]) :-
    compare(Order, A, B),
    (   Order = (<) -> C = A, merged(As, [B|Bs], Cs)
    ;   Order = (>) -> C = B, merged([A|As], Bs, Cs)
    ;   C = A, merged(As, Bs, Cs)
    ).
law(( factors_only(L), length(P, 30), append(P, _, L), !, last(P, X) ), P-X,
    [[1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 27, 30, 32, 36, 40, 45, 48, 50, 54, 60,
     64, 72, 75, 80]-80]).

% The sieve, a filter for every prime that was found
primes(Ps) :- freeze(Ps, ( all_from(2, Ns), sieved(Ns, Ps) )).
all_from(N, Ns) :- freeze(Ns, ( Ns = [N|Ns1], N1 is N + 1, all_from(N1, Ns1) )).
sieved(Ns, Ps) :- freeze(Ps, ( Ns = [P|Ns1], Ps = [P|Ps1], without(Ns1, P, Ns2), sieved(Ns2, Ps1) )).
without(Ns, P, Ms) :- freeze(Ms, without_now(Ns, P, Ms)).
without_now([N|Ns], P, Ms) :-
    ( N mod P =:= 0 -> without_now(Ns, P, Ms) ; Ms = [N|Ms1], without(Ns, P, Ms1) ).
law(( primes(L), once(( nth1(N, L, X), X > 100 )) ), N-X, [26-101]).

% Two that speak in turn: each waits for what the other says.
speaking(Says, Hears, N) :- freeze(Hears, one_more(Hears, N, Says)).
one_more([N|_], N, [stop]) :- !.
one_more([X|Hears], N, [Y|Says]) :- Y is X + 1, speaking(Says, Hears, N).
answering(Hears, Says) :- freeze(Hears, twice(Hears, Says)).
twice([stop|_], []) :- !.
twice([X|Hears], [Y|Says]) :- Y is X * 2, answering(Hears, Says).
law(( speaking(A, B, 46), answering(A, C), B = [1|C] ), A-B, []).

% Constraints that are tested as soon as they can be
different_all([]).
different_all([X|Xs]) :- maplist(dif(X), Xs), different_all(Xs).
law(( Ws = [S, E, N, D, M, O, R, Y], different_all(Ws), M = 1,
      foldl(column, [D+E=Y, N+R=E, E+O=N, S+M=O], 0, M), S > 0 ), Ws, [[9, 5, 6, 7, 1, 0, 8, 2]]).
digit(X) :- between(0, 9, X).
column(A+B=C, Carry0, Carry) :-
    digit(A), digit(B), Sum is A + B + Carry0, C is Sum mod 10, Carry is Sum // 10.

% Bounds that grow until there is an answer: the shortest list of moves is found first.
poured(jugs(A, B), fill_a, jugs(3, B)) :- A < 3.
poured(jugs(A, B), fill_b, jugs(A, 5)) :- B < 5.
poured(jugs(A, B), empty_a, jugs(0, B)) :- A > 0.
poured(jugs(A, B), empty_b, jugs(A, 0)) :- B > 0.
poured(jugs(A, B), a_to_b, jugs(A1, B1)) :- A > 0, B < 5, N is min(A, 5 - B), A1 is A - N, B1 is B + N.
poured(jugs(A, B), b_to_a, jugs(A1, B1)) :- B > 0, A < 3, N is min(B, 3 - A), A1 is A + N, B1 is B - N.
moves(State, Goal, _, []) :- \+ State \= Goal, State = Goal.
moves(State, Goal, Been, [Move|Moves]) :-
    poured(State, Move, Next), \+ memberchk(Next, Been),
    moves(Next, Goal, [Next|Been], Moves).
law(once(( length(Moves, _), moves(jugs(0, 0), jugs(_, 4), [jugs(0, 0)], Moves) )), Moves,
    [[fill_b, b_to_a, empty_a, b_to_a, fill_b, b_to_a]]).
law(aggregate_all(count, moves(jugs(0, 0), jugs(_, 4), [jugs(0, 0)], _), N), N, [31]).

% A mistake at the bottom of a deep call comes up to where it is expected, and every level is told once.
depth_sum(0, _) :- throw(bottom).
depth_sum(N, S) :- M is N - 1, setup_call_cleanup(true, depth_sum(M, S0), asked(_)), S is S0 + N.
law(questions(catch(depth_sum(50, _), bottom, true), A), A, [50]).
plain_sum(0, 0) :- !.
plain_sum(N, S) :- M is N - 1, plain_sum(M, S0), S is S0 + N.
law(plain_sum(100000, S), S, [5000050000]).
nested(0, end) :- !.
nested(N, f(N, T)) :- M is N - 1, nested(M, T).
depth_of(end, 0).
depth_of(f(_, T), N) :- depth_of(T, M), N is M + 1.
law(( nested(100000, T), depth_of(T, N), copy_term(T, U), T == U ), N, [100000]).
% Functions of numbers, whose results go up through many calls

tak(X, Y, Z, A) :- X =< Y, !, A = Z.
tak(X, Y, Z, A) :-
    X1 is X - 1, Y1 is Y - 1, Z1 is Z - 1,
    tak(X1, Y, Z, A1), tak(Y1, Z, X, A2), tak(Z1, X, Y, A3),
    tak(A1, A2, A3, A).
ackermann(0, N, R) :- !, R is N + 1.
ackermann(M, 0, R) :- !, M1 is M - 1, ackermann(M1, 1, R).
ackermann(M, N, R) :- N1 is N - 1, ackermann(M, N1, R1), M1 is M - 1, ackermann(M1, R1, R).
law(( tak(12, 8, 4, A), ackermann(2, 6, B) ), A-B, [5-15]).

moved(0, _, _, _) --> !.
moved(N, A, B, C) --> { M is N - 1 }, moved(M, A, C, B), [A-B], moved(M, C, B, A).
law(( phrase(moved(3, a, b, c), Moves), phrase(moved(10, a, b, c), Many), length(Many, N) ), N-Moves,
    [1023-[a-b, a-c, b-c, a-b, c-a, c-b, a-b]]).

% The longest way to 1 under 1000, found by a loop that only keeps the best
steps(1, N, N) :- !.
steps(X, N0, N) :- N1 is N0 + 1, ( X /\ 1 =:= 0 -> Y is X >> 1 ; Y is 3 * X + 1 ), steps(Y, N1, N).
longest(Max, Best) :- longest(1, Max, 0-0, Best).
longest(X, Max, Best, Best) :- X > Max, !.
longest(X, Max, N0-X0, Best) :-
    steps(X, 0, N),
    ( N > N0 -> Best1 = N-X ; Best1 = N0-X0 ),
    X1 is X + 1, longest(X1, Max, Best1, Best).
law(longest(1000, B), B, [178-871]).
law(aggregate_all(max(N, X), ( between(1, 1000, X), steps(X, 0, N) ), M), M, [max(178, 871)]).

prime(2).
prime(N) :- N > 2, N mod 2 =\= 0, \+ divided(N, 3).
divided(N, D) :- D * D =< N, ( N mod D =:= 0 -> true ; D1 is D + 2, divided(N, D1) ).
law(( aggregate_all(count, ( between(1, 1000, N), prime(N) ), C),
     aggregate_all(sum(N), ( between(1, 1000, N), prime(N) ), S) ), C-S, [168-76127]).
factors(N, Fs) :- factors(N, 2, Fs).
factors(1, _, []) :- !.
factors(N, D, Fs) :-
    (   D * D > N -> Fs = [N]
    ;   N mod D =:= 0 -> Fs = [D|Fs1], M is N // D, factors(M, D, Fs1)
    ;   D1 is D + 1, factors(N, D1, Fs)
    ).
law(( member(N, [1, 97, 360, 1001, 65537, 600851475143]), factors(N, Fs) ), N-Fs,
    [1-[], 97-[97], 360-[2, 2, 2, 3, 3, 5], 1001-[7, 11, 13], 65537-[65537],
     600851475143-[71, 839, 1471, 6857]]).

% Ways to write a number as a sum, by a table that is passed on
partitions(N, P) :-
    numlist(1, N, Ns), length(Zeros, N), maplist(=(0), Zeros),
    foldl(with_part, Ns, [1|Zeros], Ways), last(Ways, P).
with_part(Part, Ways0, Ways) :-
    length(Before, Part), maplist(=(0), Before), added(Ways0, Before, [], Ways).
added([], _, _, []).
added([W|Ws], Front, Back, [S|Ss]) :-
    (   Front = [F|Front1] -> Back1 = Back ; reverse(Back, [F|Front1]), Back1 = []   ),
    S is W + F, added(Ws, Front1, [S|Back1], Ss).
law(( member(N, [1, 5, 30, 100]), partitions(N, P) ), P, [1, 7, 5604, 190569292]).

% The last one of a circle, by a queue whose end is open
last_of_circle(N, K, Last) :-
    numlist(1, N, Ns), append(Ns, End, Queue), counted_out(N, K, Queue, End, Last).
counted_out(1, _, [Last|_], _, Last) :- !.
counted_out(N, K, Queue, End, Last) :-
    K1 is K - 1, turned(K1, Queue, End, [_|Queue1], End1),
    N1 is N - 1, counted_out(N1, K, Queue1, End1, Last).
turned(0, Queue, End, Queue, End) :- !.
turned(K, [X|Queue], [X|End0], Queue1, End) :- K1 is K - 1, turned(K1, Queue, End0, Queue1, End).
law(( last_of_circle(41, 3, X), last_of_circle(1, 5, Y), last_of_circle(7, 1, Z) ), X-Y-Z, [31-1-7]).

% Sorting in four ways, which agree with the built-in one
random_list(0, _, []) :- !.
random_list(N, S, [X|Xs]) :-
    X is S mod 1000, S1 is (S * 1103515245 + 12345) mod 2147483648,
    N1 is N - 1, random_list(N1, S1, Xs).
quick([]) --> [].
quick([X|Xs]) --> { parted(Xs, X, Small, Large) }, quick(Small), [X], quick(Large).
parted([], _, [], []).
parted([Y|Ys], X, [Y|Ss], Ls) :- Y =< X, !, parted(Ys, X, Ss, Ls).
parted([Y|Ys], X, Ss, [Y|Ls]) :- parted(Ys, X, Ss, Ls).
merge_sorted([], []) :- !.
merge_sorted([X], [X]) :- !.
merge_sorted(Xs, Ys) :-
    halved(Xs, As, Bs), merge_sorted(As, As1), merge_sorted(Bs, Bs1), both_merged(As1, Bs1, Ys).
halved([], [], []).
halved([X|Xs], [X|Bs], As) :- halved(Xs, As, Bs).
both_merged([], Ys, Ys) :- !.
both_merged(Xs, [], Xs) :- !.
both_merged([X|Xs], [Y|Ys], [X|Zs]) :- X =< Y, !, both_merged(Xs, [Y|Ys], Zs).
both_merged(Xs, [Y|Ys], [Y|Zs]) :- both_merged(Xs, Ys, Zs).
in_tree(leaf, X, tree(leaf, X, leaf)).
in_tree(tree(L, Y, R), X, T) :-
    ( X =< Y -> T = tree(L1, Y, R), in_tree(L, X, L1) ; T = tree(L, Y, R1), in_tree(R, X, R1) ).
in_order(leaf) --> [].
in_order(tree(L, X, R)) --> in_order(L), [X], in_order(R).
inserted(X, [Y|Ys], [Y|Zs]) :- X > Y, !, inserted(X, Ys, Zs).
inserted(X, Ys, [X|Ys]).
sorted_by(quick, L, S) :- phrase(quick(L), S).
sorted_by(merge, L, S) :- merge_sorted(L, S).
sorted_by(tree, L, S) :- foldl([X, T0, T]>>in_tree(T0, X, T), L, leaf, Tree), phrase(in_order(Tree), S).
sorted_by(insertion, L, S) :- foldl(inserted, L, [], S).
law(( random_list(300, 7, L), msort(L, Sorted), sorted_by(Way, L, S),
     ( S == Sorted -> A = right ; A = wrong ) ), Way-A,
    [quick-right, merge-right, tree-right, insertion-right]).

% Codes for letters by how often they come: the rarest two are joined until one tree is left.
codes(Frequencies, Codes) :-
    list_to_heap(Frequencies, Heap), joined_in(Heap, Tree),
    findall(Letter-Code, ( leaf_of(Tree, Letter, Bits), atomic_list_concat(Bits, Code) ), Codes0),
    msort(Codes0, Codes).
joined_in(Heap, Tree) :-
    get_from_heap(Heap, F1, T1, Heap1),
    (   get_from_heap(Heap1, F2, T2, Heap2)
    ->  F is F1 + F2, add_to_heap(Heap2, F, both(T1, T2), Heap3), joined_in(Heap3, Tree)
    ;   Tree = T1
    ).
leaf_of(both(T, _), X, [0|Bits]) :- leaf_of(T, X, Bits).
leaf_of(both(_, T), X, [1|Bits]) :- leaf_of(T, X, Bits).
leaf_of(X, X, []) :- atom(X).
law(( codes([45-a, 13-b, 12-c, 16-d, 9-e, 5-f], L) ), L,
    [[a-'0', b-'101', c-'100', d-'111', e-'1101', f-'1100']]).

% The next term says how the one before looks.
said(Digits, Next) :- phrase(groups(Next), Digits).
groups([]) --> \+ [_], !.
groups([N, D|Rest]) --> [D], same(D, 1, N), groups(Rest).
same(D, N0, N) --> [D], !, { N1 is N0 + 1 }, same(D, N1, N).
same(_, N, N) --> [].
law(( foldl([_, A, B]>>said(A, B), [2, 3, 4, 5, 6, 7], [1], L), atomic_list_concat(L, T),
     numlist(2, 20, Ns), foldl([_, A, B]>>said(A, B), Ns, [1], M), length(M, N) ), T-N,
    ['13112221'-302]).

% The determinant by elimination with fractions, and by its definition
determinant([], 1) :- !.
determinant(Rows, D) :-
    (   select([P|Ps], Rows, Rest), P =\= 0
    ->  nth0(I, Rows, [P|Ps]), !,
        maplist(less(P, Ps), Rest, Smaller), determinant(Smaller, D0),
        ( I mod 2 =:= 0 -> D is P * D0 ; D is -P * D0 )
    ;   D = 0
    ).
less(P, Ps, [X|Xs], Ys) :- F is X rdiv P, maplist([A, B, C]>>( C is B - F * A ), Ps, Xs, Ys).
by_definition([], 1) :- !.
by_definition([Row|Rows], D) :-
    findall(T,
            ( nth0(I, Row, X), maplist([R, S]>>nth0(I, R, _, S), Rows, Minor),
              by_definition(Minor, D0), T is (-1) ** I * X * D0 ),
            Ts),
    sum_list(Ts, D).
law(( member(M, [[[2, 0, 1], [1, 3, 2], [1, 1, 1]], [[0, 1], [1, 0]], [[1, 2], [2, 4]],
     [[4, 3, 2, 1], [0, 1, 4, 2], [3, 3, 3, 1], [1, 0, 0, 7]]]), determinant(M, A),
     by_definition(M, B) ), A-B, [0-0, -1- -1, 0-0, -37- -37]).
% Decisions: which cut takes away what, and which conditions leave something behind

% What a law of a family tree says when a name is unknown, known once or known more often
born_in(ada, london). born_in(alan, london). born_in(kurt, brno). born_in(emmy, erlangen).
moved_to(alan, princeton). moved_to(kurt, princeton). moved_to(kurt, vienna).
place_of(X, P) :- ( moved_to(X, P0) *-> P = to(P0) ; born_in(X, P0) -> P = stayed(P0) ; P = unknown ).
law(( member(X, [ada, kurt, max]), place_of(X, P) ), X-P,
    [ada-stayed(london), kurt-to(princeton), kurt-to(vienna), max-unknown]).
law(findall(P, ( place_of(kurt, P), ! ), L), L, [[to(princeton)]]).
law(( place_of(kurt, P), P \= to(princeton) ), P, [to(vienna)]).
both_places(X, L) :-
    ( setof(P, moved_to(X, P), L0) -> true ; L0 = [] ),
    ( born_in(X, B) -> L = [B|L0] ; L = L0 ).
law(( member(X, [ada, kurt, max]), both_places(X, L) ), X-L,
    [ada-[london], kurt-[brno, princeton, vienna], max-[]]).

% A cut in a condition belongs to the condition, one in a branch to the clause.
rated(X, low) :- ( X < 0, ! -> fail ; X < 10 ).
rated(X, middle) :- ( member(Y, [1, 2, 3]), Y * 10 > X, ! -> X >= 10 ; fail ).
rated(X, high) :- ( X >= 30 -> ! ; X >= 20, X < 25 -> true ; fail ).
rated(X, odd) :- \+ ( Y is X mod 2, !, Y =:= 0 ).
rated(_, any).
law(( member(X, [-3, 5, 12, 21, 24, 27, 30, 31]), findall(R, rated(X, R), Rs) ), X-Rs,
    [-3-[odd, any], 5-[low, odd, any], 12-[middle, any], 21-[middle, high, odd, any],
     24-[middle, high, any], 27-[middle, odd, any], 30-[high], 31-[high]]).
first_big(L, X) :- ( member(X, L), X > 10, ! ; X = none ).
first_big(_, never).
law(( member(L, [[1, 20, 30], [1, 2], []]), findall(X, first_big(L, X), Xs) ), Xs,
    [[20], [none, never], [none, never]]).
called_cut(L, X) :- call(( member(X, L), ! )).
called_cut(_, second).
law(findall(X, called_cut([1, 2, 3], X), L), L, [[1, second]]).
within(X) :- catch(( member(X, [1, 2, 3]), X > 1, ! ), _, true).
within(4) :- findall(Y, ( member(Y, [1, 2, 3]), ! ), [1]), forall(( member(Y, [1, 2]), ! ), Y < 2).
within(5) :- \+ \+ ( member(Y, [1, 2]), Y > 1, ! ), !.
within(6).
law(findall(X, within(X), L), L, [[2, 4, 5]]).
chosen(X, Y) :- ( X = 1, ( Y = a ; Y = b ) ; X = 2, !, ( Y = c ; Y = d ) ; X = 3, Y = e ).
chosen(4, f).
law(findall(X-Y, chosen(X, Y), L), L, [[1-a, 1-b, 2-c, 2-d]]).
law(findall(Y, chosen(3, Y), L), L, [[e]]).
kept_cut(X) :- G = ( member(X, [1, 2, 3]), ! ), G.
kept_cut(0).
law(findall(X, kept_cut(X), L), L, [[1, 0]]).

% Clauses chosen by what an argument is
sum_of_tree(T, S) :- integer(T), !, S = T.
sum_of_tree([], 0) :- !.
sum_of_tree([H|T], S) :- !, sum_of_tree(H, A), sum_of_tree(T, B), S is A + B.
sum_of_tree(T, S) :- compound(T), !, T =.. [_|Args], sum_of_tree(Args, S).
sum_of_tree(_, 0).
law(( member(T, [7, a, [1, [2, 3], x], f(1, g(2, [3]), 4.0), "text", _, f(X, X)]),
     sum_of_tree(T, S) ), S, [7, 0, 6, 6, 0, 0, 0]).
between_steps(L, H, _) :- L > H, !, fail.
between_steps(L, _, L).
between_steps(L, H, X) :- L1 is L + 2, between_steps(L1, H, X).
law(findall(X, between_steps(1, 8, X), L), L, [[1, 3, 5, 7]]).
law(( between_steps(1, 8, X), X > 3 ), X, [5, 7]).

% A game of taking one, two or three, where the last one wins: a number is won if some move
% leads to one that is lost.
won(N, Move) :- member(Move, [1, 2, 3]), Move =< N, Left is N - Move, \+ won(Left, _), !.
law(( between(1, 12, N), \+ won(N, _) ), N, [4, 8, 12]).
law(( between(9, 13, N), ( won(N, M) -> true ; M = none ) ), N-M, [9-1, 10-2, 11-3, 12-none, 13-1]).
% Three in a row on nine fields: with the best moves nobody wins.
line(1, 2, 3). line(4, 5, 6). line(7, 8, 9). line(1, 4, 7).
line(2, 5, 8). line(3, 6, 9). line(1, 5, 9). line(3, 5, 7).
has_won(P, Board) :-
    line(A, B, C),
    arg(A, Board, PA), PA == P, arg(B, Board, PB), PB == P, arg(C, Board, PC), PC == P, !.
other(x, o). other(o, x).
value(Board, P, V) :-
    other(P, Q),
    (   has_won(Q, Board) -> V = -1
    ;   \+ ( arg(_, Board, F), F == - ) -> V = 0
    ;   best_reply(1, Board, P, Q, -2, V)
    ).
best_reply(I, Board, P, Q, Best, V) :-
    (   ( I > 9 ; Best >= 1 ) -> V = Best
    ;   arg(I, Board, -)
    ->  duplicate_term(Board, Next), nb_setarg(I, Next, P), value(Next, Q, V0), Best1 is max(Best, -V0),
        I1 is I + 1, best_reply(I1, Board, P, Q, Best1, V)
    ;   I1 is I + 1, best_reply(I1, Board, P, Q, Best, V)
    ).
law(( member(B-P, [b(x, o, x, o, -, -, -, -, -)-x, b(x, -, -, -, o, -, -, -, x)-o,
     b(x, x, -, o, o, -, -, -, -)-o, b(x, x, o, -, -, -, -, -, o)-x]), value(B, P, V) ), V,
    [1, 0, 1, -1]).

% Colours for a map, where neighbours differ
neighbours([w-n, w-s, n-s, n-q, s-q, s-v, s-new, q-new, new-v]).
coloured(Map) :-
    neighbours(Ps), findall(X, ( member(A-B, Ps), ( X = A ; X = B ) ), Xs0), sort([t|Xs0], Xs),
    findall(X-_, member(X, Xs), Map), coloured_from(Map, Map, Ps).
coloured_from([], _, _).
coloured_from([X-C|Rest], Map, Ps) :-
    member(C, [red, green, blue]),
    \+ ( ( member(X-Y, Ps) ; member(Y-X, Ps) ), member(Y-D, Map), D == C ),
    coloured_from(Rest, Map, Ps).
law(( aggregate_all(count, coloured(_), N), once(coloured(M)) ), N-M,
    [18-[n-red, new-red, q-green, s-blue, t-red, v-green, w-green]]).

:- initialization(( check_laws(whole_programs), halt )).
