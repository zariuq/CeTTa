/* Linear programs, solved with rational numbers and hence exactly.
 *
 * All variables are at least 0. A state that is not solved yet is
 * program(Kind, Constraints, Integers). The latest constraint comes first, and
 * each is c(Name, Terms, Op, B) with pairs X-Q in Terms. Maximizing or
 * minimizing gives solved(Kind, Value, Values, Prices). */
:- module(simplex, [ gen_state/1, gen_state_clpr/1, gen_state_clpr/2, constraint/3, constraint/4, constraint_add/4,
                     maximize/3, minimize/3, objective/2, variable_value/3, shadow_price/3,
                     transportation/4, assignment/2 ]).
:- autoload(library(error), [must_be/2, instantiation_error/1]).
:- autoload(library(assoc), [empty_assoc/1, get_assoc/3, put_assoc/4, list_to_assoc/2]).
:- autoload(library(lists), [append/3, member/2, memberchk/2, nth1/3, reverse/2, same_length/2, sum_list/2]).

gen_state(program(exact, [], [])).
% The same computation, but it answers with floating point numbers. It has no need of the tolerance eps=E.
gen_state_clpr(State) :- gen_state_clpr([], State).
gen_state_clpr(Options, State) :-
    ( memberchk(eps=_, Options) -> true ; must_be(list, Options) ), State = program(float, [], []).

constraint(C, S0, S) :- added(C, unnamed, S0, S).
constraint(Name, C, S0, S) :- added(C, name(Name), S0, S).
added(C, Name, S0, S) :-
    unsolved(S0, Kind, Cs0, Is0),
    (   C = integral(X) -> Cs = Cs0, Is = [X|Is0]
    ;   ( C = (Left =< B), Op = (=<) ; C = (Left = B), Op = (=) ; C = (Left >= B), Op = (>=) )
    ->  linear(Left, 1, [], Terms), number_of(B, Q), Cs = [c(Name, Terms, Op, Q)|Cs0], Is = Is0
    ),
    S = program(Kind, Cs, Is).
constraint_add(Name, Left, S0, S) :-
    unsolved(S0, Kind, Cs0, Is), extended(Cs0, name(Name), Left, Cs), S = program(Kind, Cs, Is).
extended([C|Cs0], Name, Left, [D|Cs]) :-
    (   C = c(Named, Terms0, Op, B), Named == Name
    ->  linear(Left, 1, Terms0, Terms), D = c(Name, Terms, Op, B), Cs = Cs0
    ;   D = C, extended(Cs0, Name, Left, Cs)
    ).
unsolved(State, Kind, Cs, Is) :- given(State), State = program(Kind, Cs, Is).
given(State) :- ( var(State) -> instantiation_error(State) ; true ).
number_of(X, Q) :- Q is rationalize(X).

% linear(+List, +Factor, +Terms0, -Terms): the sum of the list, each variable once.
linear([], _, Terms, Terms).
linear([T|Ts], Factor, Terms0, Terms) :-
    ( nonvar(T), T = C*X -> number_of(C, Q0), Q is Factor*Q0 ; X = T, Q = Factor ),
    ( var(X) -> instantiation_error(X) ; add_term(Terms0, X, Q, Terms1) ), linear(Ts, Factor, Terms1, Terms).
add_term([], X, Q, [X-Q]).
add_term([Y-P|Terms0], X, Q, Terms) :-
    ( X == Y -> R is P+Q, Terms = [X-R|Terms0] ; Terms = [Y-P|Terms1], add_term(Terms0, X, Q, Terms1) ).

maximize(Objective, S0, S) :- optimum(Objective, 1, S0, S).
minimize(Objective, S0, S) :- optimum(Objective, -1, S0, S).
optimum(Objective, Sign, S0, S) :-
    '$skip_list'(_, Objective, End), ( End == [] -> true ; var(End) ),
    unsolved(S0, Kind, Cs0, Is), linear(Objective, Sign, [], Goal), tightened(Cs0, Is, [], Cs),
    empty_assoc(None), variables(Cs, None, Seen, Xs, Ys), new_variables(Goal, Seen, _, Ys, []),
    branch(Cs, program(Goal, Xs, Is), none, none, best(V, Values0, Prices0)),
    answer(Kind, Sign, V, Value), answers(Values0, Kind, 1, Values), answers(Prices0, Kind, Sign, Prices),
    S = solved(Kind, Value, Values, Prices).
answer(Kind, Sign, V, Value) :- ( Kind == float -> Value is float(Sign*V) ; Value is Sign*V ).
answers([], _, _, []).
answers([X-V|Pairs], Kind, Sign, [X-W|Rest]) :- answer(Kind, Sign, V, W), answers(Pairs, Kind, Sign, Rest).

objective(S, Value) :- given(S), S = solved(_, Value, _, _).
variable_value(S, X, Value) :-
    given(S), S = solved(Kind, _, Values, _),
    ( value_of(Values, X, V) -> true ; answer(Kind, 1, 0, V) ), Value = V.
shadow_price(S, Name, Price) :- given(S), S = solved(_, _, _, Prices), memberchk(name(Name)-P, Prices), Price = P.
value_of([Y-V|Pairs], X, Value) :- ( X == Y -> Value = V ; value_of(Pairs, X, Value) ).

% The variables in the order in which they occur first.
variables([], Seen, Seen, Xs, Xs).
variables([c(_, Terms, _, _)|Cs], Seen0, Seen, Xs, Rest) :- new_variables(Terms, Seen0, Seen1, Xs, Ys), variables(Cs, Seen1, Seen, Ys, Rest).
new_variables([], Seen, Seen, Xs, Xs).
new_variables([X-_|Terms], Seen0, Seen, Xs, Rest) :-
    (   get_assoc(X, Seen0, _) -> Seen1 = Seen0, Xs = Ys ; put_assoc(X, Seen0, seen, Seen1), Xs = [X|Ys] ),
    new_variables(Terms, Seen1, Seen, Ys, Rest).

% ---- Integers --------------------------------------------------------

% tightened(+Constraints, +Integers, +Cs0, -Cs): in the reverse order. A sum of
% integers with integer factors is a multiple of the greatest common divisor
% of the factors, and the limit becomes one, too.
tightened([], _, Cs, Cs).
tightened([C0|Cs0], Is, Cs1, Cs) :-
    C0 = c(Name, Terms, Op, B0),
    (   Is = [_|_], \+ ( member(X-Q, Terms), Q =\= 0, \+ integral(Is, X) ), primitive(Terms, F, _)
    ->  rounded(Op, B0*F, N), B is N rdiv F, C = c(Name, Terms, Op, B)
    ;   C = C0
    ),
    tightened(Cs0, Is, [C|Cs1], Cs).
integral([Y|Ys], X) :- ( X == Y -> true ; integral(Ys, X) ).
rounded(=<, V, N) :- N is floor(V).
rounded(>=, V, N) :- N is ceiling(V).
rounded(=, V, N) :- N is V, integer(N).
% primitive(+Terms, -F, -Sum): F times the factors are integers without a common divisor, Sum is their absolute sum.
primitive(Terms, F, Sum) :- divisors(Terms, 1, M, 0, G, 0, S), G > 0, F is M rdiv G, Sum is S*F.
divisors([], M, M, G, G, S, S).
divisors([_-Q|Terms], M0, M, G0, G, S0, S) :-
    M1 is lcm(M0, denominator(Q)), G1 is gcd(G0*(M1//M0), numerator(Q*M1)), S1 is S0+abs(Q), divisors(Terms, M1, M, G1, G, S1, S).

% branch(+Constraints, +Program, +Near, +Best0, -Best): if a variable that must
% be an integer is not one in the relaxed optimum, it is less or greater. A
% branch that cannot give more than is known already is left.
%
% If there is a best solution, one is near the relaxed optimum: no value differs
% by more than the number of variables times the largest determinant of the
% coefficients, taken as integers (Cook, Gerards, Schrijver and Tardos,
% Sensitivity theorems in integer linear programming, 1986). What is further
% away is not looked at, so there is an end even without any solution.
branch(Cs, Program, Near0, Best0, Best) :-
    Program = program(Goal, Xs, Is),
    (   relaxed(Cs, Goal, Xs, Best1), better(Best1, Best0)
    ->  Best1 = best(_, Values, _),
        (   fractional(Is, Values, X, V)
        ->  ( Near0 == none -> distance(Cs, Xs, D), Near = near(Values, D) ; Near = Near0, Near = near(_, D) ),
            Near = near(Relaxed, _), value_of(Relaxed, X, Y), Least is Y-D, Most is Y+D,
            Low is min(floor(V), floor(Most)), High is max(floor(V)+1, ceiling(Least)),
            ( Low >= Least -> bounded(Cs, X, =<, Low, Below), branch(Below, Program, Near, Best0, Best2) ; Best2 = Best0 ),
            ( High =< Most -> bounded(Cs, X, >=, High, Above), branch(Above, Program, Near, Best2, Best) ; Best = Best2 )
        ;   Best = Best1
        )
    ;   Best = Best0
    ).
better(best(V, _, _), Best) :- ( Best = best(W, _, _) -> V > W ; true ).
fractional([I|Is], Values, X, V) :-
    ( value_of(Values, I, W), \+ integer(W) -> X = I, V = W ; fractional(Is, Values, X, V) ).
% The bounds of the branches come last, one of each kind for a variable.
bounded([], X, Op, B, [c(bound, [X-1], Op, B)]).
bounded([C|Cs], X, Op, B, Ds) :-
    ( C = c(bound, [Y-_], Op, _), X == Y -> Ds = [c(bound, [X-1], Op, B)|Cs] ; Ds = [C|Es], bounded(Cs, X, Op, B, Es) ).
% No determinant is greater than the product of the sums of its rows.
distance(Cs, Xs, D) :- row_sums(Cs, Sums), msort(Sums, Sorted), reverse(Sorted, Greatest), length(Xs, N), product(Greatest, N, N, D).
row_sums([], []).
row_sums([c(_, Terms, _, _)|Cs], Sums) :- ( primitive(Terms, _, Sum) -> Sums = [Sum|Rest] ; Sums = Rest ), row_sums(Cs, Rest).
product(Sums, N, D0, D) :- ( N > 0, Sums = [S|Rest] -> D1 is D0*S, N1 is N-1, product(Rest, N1, D1, D) ; D = D0 ).

% ---- The simplex method ----------------------------------------------

% The columns of the table are the variables, one slack for each inequality,
% and at the end an artificial variable for each constraint that zeros do not
% satisfy. In row(J, Q, As) the variable of column J has the value Q, and the
% others change it by As. One more such row stands for the objective.
relaxed(Cs, Goal, Xs, best(Value, Values, Prices)) :-
    length(Xs, N), slacks(Cs, N, Slacks), forms(Cs, N, Slacks, Last, Forms),
    table(Forms, Xs, N, Last, Rows0), ( Last =:= Slacks -> Rows1 = Rows0 ; feasible(Rows0, Slacks, Last, Rows1) ),
    coefficients(Xs, Goal, Costs0), repeated(N, Last, 0, Zeros), append(Costs0, Zeros, Costs),
    priced(Rows1, Costs, row(0, 0, Costs), Z), improved(Z, Rows1, Slacks, row(_, Minus, Reduced), Rows),
    Value is -Minus, values(Xs, 1, Rows, Values), prices(Forms, Reduced, Prices).
slacks([], N, N).
slacks([c(_, _, Op, _)|Cs], N0, N) :- ( Op == (=) -> N1 = N0 ; N1 is N0+1 ), slacks(Cs, N1, N).

% forms(+Constraints, +Slack, +Artificial, -Last, -Forms): f(Name, Terms, Sign, Q, Own, J, Price) with a constant
% Q that is not negative, the entries Own in the further columns, and J the column that is basic at first. The
% price of the constraint is F times what the objective loses in column K, for Price = K-F.
forms([], _, Last, Last, []).
forms([c(Name, Terms, Op, B)|Cs], S0, A0, Last, [f(Name, Terms, Sign, Q, Own, J, Price)|Forms]) :-
    ( B < 0 -> Sign = -1, Q is -B, opposite(Op, D) ; Sign = 1, Q = B, D = Op ), Loss is -Sign,
    (   D == (=<) -> S is S0+1, A = A0, Own = [S-1], J = S, Price = S-Loss
    ;   D == (>=) -> S is S0+1, A is A0+1, Own = [S-(-1), A-1], J = A, Price = S-Sign
    ;   S = S0, A is A0+1, Own = [A-1], J = A, Price = A-Loss
    ),
    forms(Cs, S, A, Last, Forms).
opposite(=<, >=).
opposite(>=, =<).
opposite(=, =).
table([], _, _, _, []).
table([f(_, Terms, Sign, Q, Own, J, _)|Forms], Xs, N, Last, [row(J, Q, As)|Rows]) :-
    coefficients(Xs, Terms, Cs), signed(Cs, Sign, Bs), First is N+1, entries(First, Last, Own, Es), append(Bs, Es, As), table(Forms, Xs, N, Last, Rows).
coefficients([], _, []).
coefficients([X|Xs], Terms, [Q|Qs]) :- ( value_of(Terms, X, Q) -> true ; Q = 0 ), coefficients(Xs, Terms, Qs).
signed(Cs, Sign, Bs) :- ( Sign =:= 1 -> Bs = Cs ; times(Cs, Sign, Bs) ).
entries(J, Last, Own, Es) :-
    (   J > Last -> Es = []
    ;   ( Own = [J-V|Rest] -> true ; V = 0, Rest = Own ), Es = [V|Vs], J1 is J+1, entries(J1, Last, Rest, Vs)
    ).
repeated(From, To, V, Vs) :- ( From >= To -> Vs = [] ; Vs = [V|Rest], From1 is From+1, repeated(From1, To, V, Rest) ).

% The artificial variables have to become 0. One that is still basic then
% leaves its row to another variable, if the row has any.
feasible(Rows0, Slacks, Last, Rows) :-
    repeated(0, Slacks, 0, Zeros), repeated(Slacks, Last, -1, Losses), append(Zeros, Losses, Costs),
    priced(Rows0, Costs, row(0, 0, Costs), Z), improved(Z, Rows0, Slacks, row(_, 0, _), Rows1), without_artificials(Rows1, Rows1, Slacks, Rows).
without_artificials([], Rows, _, Rows).
without_artificials([row(J, _, As)|Todo], Rows0, Slacks, Rows) :-
    (   J > Slacks, nonzero(As, 1, Slacks, E)
    ->  pivot(row(J, 0, As), E, row(0, 0, As), Rows0, _, Rows1), without_artificials(Rows1, Rows1, Slacks, Rows)
    ;   without_artificials(Todo, Rows0, Slacks, Rows)
    ).
nonzero([A|As], J, Last, E) :- J =< Last, ( A =\= 0 -> E = J ; J1 is J+1, nonzero(As, J1, Last, E) ).

% What the objective gains by each variable, given what the basic ones do.
priced([], _, Z, Z).
priced([row(J, Q, As)|Rows], Costs, Z0, Z) :- nth1(J, Costs, C), eliminated(Z0, C, row(J, Q, As), Z1), priced(Rows, Costs, Z1, Z).
% The column that gains most enters, and of the rows that limit it most the
% one with the first variable leaves. A row with a 0 allows no gain, and such
% steps could go round in a circle. After some of them in a row the first
% column that gains enters: with that rule no table comes twice.
improved(Z, Rows0, Last, Z1, Rows) :- improved(Z, Rows0, Last, 0, Z1, Rows).
improved(Z0, Rows0, Last, Idle0, Z, Rows) :-
    (   Z0 = row(_, _, Gains), rule(Idle0, Rule), gaining(Rule, Gains, 1, Last, E)
    ->  leaving(Rows0, E, none, Row), Row = row(_, Q, _), ( Q =:= 0 -> Idle is Idle0+1 ; Idle = 0 ),
        pivot(Row, E, Z0, Rows0, Z1, Rows1), improved(Z1, Rows1, Last, Idle, Z, Rows)
    ;   Z = Z0, Rows = Rows0
    ).
rule(Idle, Rule) :- ( Idle > 40 -> Rule = first ; Rule = most ).
gaining(first, [G|Gs], J, Last, E) :- J =< Last, ( G > 0 -> E = J ; J1 is J+1, gaining(first, Gs, J1, Last, E) ).
gaining(most, Gains, J, Last, E) :- most(Gains, J, Last, 0, none, E), E \== none.
most(Gains, J, Last, Most, E0, E) :-
    (   Gains = [G|Gs], J =< Last -> J1 is J+1, ( G > Most -> most(Gs, J1, Last, G, J, E) ; most(Gs, J1, Last, Most, E0, E) )
    ;   E = E0
    ).
leaving([], _, limit(_, Row), Row).
leaving([Row|Rows], E, Limit0, Best) :-
    Row = row(J, Q, As), nth1(E, As, A),
    (   A > 0, R is Q rdiv A, ( Limit0 = limit(R0, row(I, _, _)) -> ( R < R0 -> true ; R =:= R0, J < I ) ; true ) -> Limit = limit(R, Row)
    ;   Limit = Limit0
    ),
    leaving(Rows, E, Limit, Best).
pivot(row(J, Q0, As0), E, Z0, Rows0, Z, Rows) :-
    nth1(E, As0, P), F is 1 rdiv P, Q is Q0*F, times(As0, F, As), New = row(E, Q, As),
    entering_row(Z0, E, New, Z), replaced(Rows0, J, E, New, Rows).
replaced([], _, _, _, []).
replaced([Row0|Rows0], J, E, New, [Row|Rows]) :-
    ( Row0 = row(J, _, _) -> Row = New ; entering_row(Row0, E, New, Row) ), replaced(Rows0, J, E, New, Rows).
entering_row(Row0, E, New, Row) :- Row0 = row(_, _, As), nth1(E, As, F), eliminated(Row0, F, New, Row).
eliminated(Row0, F, row(_, P, Bs), Row) :-
    ( F =:= 0 -> Row = Row0 ; Row0 = row(J, Q0, As), Q is Q0-F*P, less(As, F, Bs, Cs), Row = row(J, Q, Cs) ).
less([], _, [], []).
less([A|As], F, [B|Bs], [C|Cs]) :- ( B =:= 0 -> C = A ; C is A-F*B ), less(As, F, Bs, Cs).
times([], _, []).
times([A|As], F, [B|Bs]) :- B is A*F, times(As, F, Bs).

values([], _, _, []).
values([X|Xs], J, Rows, [X-V|Values]) :- ( memberchk(row(J, Q, _), Rows) -> V = Q ; V = 0 ), J1 is J+1, values(Xs, J1, Rows, Values).
prices([], _, []).
prices([f(Name, _, _, _, _, _, K-F)|Forms], Gains, [Name-Price|Prices]) :- nth1(K, Gains, G), Price is F*G, prices(Forms, Gains, Prices).

% ---- Transportation --------------------------------------------------

% A plan ships everything through m+n-1 routes that connect all places
% without a circle. The routes in use give each place a potential. A route
% that costs less than its two potentials improves the plan: along the circle
% that it closes, shipments change by turns.
transportation(Supplies, Demands, Costs, Transport) :-
    '$skip_list'(_, Supplies, End), ( var(End) -> must_be(list, Demands) ; true ),  % a wrong type comes first
    must_be(list, Supplies), must_be(list, Demands),
    same_length(Supplies, Costs), same_widths(Costs, Demands),
    all_numbers(Supplies, Ss), all_numbers(Demands, Ds), cost_rows(Costs, Rows),
    \+ negative(Ss), \+ negative(Ds), sum_list(Ss, Sum), sum_list(Ds, Sum),
    length(Ss, M), length(Ds, N), Table =.. [costs|Rows],
    (   ( M =:= 0 ; N =:= 0 ) -> Routes = []
    ;   first_plan(Ss, Ds, 1, 1, Routes0), cheaper(Routes0, Table, M, N, Routes)
    ),
    shipments(1, M, N, Routes, Transport).
assignment(Costs, Assignment) :- must_be(list, Costs), ones(Costs, Ones), transportation(Ones, Ones, Costs, Assignment).
ones([], []).
ones([_|Xs], [1|Ones]) :- ones(Xs, Ones).
% The last one is evaluated first.
all_numbers([], []).
all_numbers([X|Xs], [Q|Qs]) :- all_numbers(Xs, Qs), number_of(X, Q).
negative([Q|Qs]) :- ( Q < 0 -> true ; negative(Qs) ).
cost_rows([], []).
cost_rows([Cs|Css], [Row|Rows]) :- all_numbers(Cs, Qs), Row =.. [row|Qs], cost_rows(Css, Rows).
same_widths([], _).
same_widths([Row|Rows], Demands) :- same_length(Demands, Row), same_widths(Rows, Demands).

% The first plan goes from the first pair of places to the last one. It has a
% route with nothing on it where a supply and a demand are used up together.
first_plan([S|Ss], [D|Ds], I, J, [route(I, J, Q)|Routes]) :-
    Q is min(S, D),
    (   Ss == [], Ds == [] -> Routes = []
    ;   ( S > D -> true ; S =:= D, Ss == [] ) -> S1 is S-D, J1 is J+1, first_plan([S1|Ss], Ds, I, J1, Routes)
    ;   D1 is D-S, I1 is I+1, first_plan(Ss, [D1|Ds], I1, J, Routes)
    ).
cheaper(Routes0, Table, M, N, Routes) :- cheaper(Routes0, Table, M, N, 0, Routes).
cheaper(Routes0, Table, M, N, Idle0, Routes) :-
    potentials(Routes0, Table, M, Us, Vs), rule(Idle0, Rule),
    (   better_route(Rule, M, N, Table, Us, Vs, I, J)
    ->  circle(from(I), to(J), Routes0, Path), least(Path, none, route(K, L, Q)), ( Q =:= 0 -> Idle is Idle0+1 ; Idle = 0 ),
        shifted(Routes0, Path, K, L, Q, Routes1), cheaper([route(I, J, Q)|Routes1], Table, M, N, Idle, Routes)
    ;   Routes = Routes0
    ).
% The routes reach every place from the first one. Us and Vs are arrays.
potentials(Routes, Table, M, Us, Vs) :-
    links(Routes, Table, Links), keysort(Links, Sorted), grouped(Sorted, Groups), list_to_assoc(Groups, Near),
    reach([from(1)-0], Near, Places), msort(Places, All), values_only(All, Ps), length(Fs, M), append(Fs, Ts, Ps), Us =.. [u|Fs], Vs =.. [v|Ts].
links([], _, []).
links([route(I, J, _)|Routes], Table, [from(I)-link(to(J), C), to(J)-link(from(I), C)|Links]) :- cost(Table, I, J, C), links(Routes, Table, Links).
grouped([], []).
grouped([P-L|Links], [P-[L|Ls]|Groups]) :- same_place(Links, P, Ls, Rest), grouped(Rest, Groups).
same_place(Links, P, Ls, Rest) :- ( Links = [P1-L|More], P1 == P -> Ls = [L|Ls1], same_place(More, P, Ls1, Rest) ; Ls = [], Rest = Links ).
reach([], _, []).
reach([Place-P|Todo], Near0, Places) :-
    (   get_assoc(Place, Near0, Links), Links \== reached
    ->  put_assoc(Place, Near0, reached, Near), next_places(Links, P, Todo, Next), Places = [Place-P|Rest], reach(Next, Near, Rest)
    ;   reach(Todo, Near0, Places)
    ).
next_places([], _, Todo, Todo).
next_places([link(Place, C)|Links], P, Todo0, [Place-Q|Todo]) :- Q is C-P, next_places(Links, P, Todo0, Todo).
values_only([], []).
values_only([_-P|Places], [P|Ps]) :- values_only(Places, Ps).
cost(Table, I, J, C) :- arg(I, Table, Row), arg(J, Row, C).
better_route(first, M, N, Table, Us, Vs, I, J) :- first_better(1, 1, M, N, Table, Us, Vs, I, J).
better_route(most, M, N, Table, Us, Vs, I, J) :- most_better(1, 1, M, N, Table, Us, Vs, 0, none, best(I, J)).
first_better(I, J, M, N, Table, Us, Vs, I1, J1) :-
    (   J > N -> I < M, I2 is I+1, first_better(I2, 1, M, N, Table, Us, Vs, I1, J1)
    ;   cost(Table, I, J, C), arg(I, Us, P), arg(J, Vs, Q), C < P+Q -> I1 = I, J1 = J
    ;   J2 is J+1, first_better(I, J2, M, N, Table, Us, Vs, I1, J1)
    ).
most_better(I, J, M, N, Table, Us, Vs, Most, Best0, Best) :-
    (   J > N -> ( I < M -> I1 is I+1, most_better(I1, 1, M, N, Table, Us, Vs, Most, Best0, Best) ; Best = Best0 )
    ;   J1 is J+1, cost(Table, I, J, C), arg(I, Us, P), arg(J, Vs, Q), D is C-P-Q,
        ( D < Most -> most_better(I, J1, M, N, Table, Us, Vs, D, best(I, J), Best) ; most_better(I, J1, M, N, Table, Us, Vs, Most, Best0, Best) )
    ).
% circle(+From, +To, +Routes, -Path): the routes between two places, the first of them loses.
circle(From, To, Routes, Path) :- way(From, To, Routes, lose, Path), !.
way(Place, To, Routes0, Change, [Change-route(I, J, Q)|Path]) :-
    removed(Routes0, route(I, J, Q), Routes), ( Place = from(I) -> Next = to(J) ; Place = to(J), Next = from(I) ),
    ( Next == To -> Path = [] ; other(Change, Change1), way(Next, To, Routes, Change1, Path) ).
other(lose, win).
other(win, lose).
removed([R|Rs], R, Rs).
removed([R|Rs], X, [R|Ys]) :- removed(Rs, X, Ys).
% The shipments that lose limit the change. Of equal ones the first leaves the plan.
least([], Route, Route).
least([Change-Route|Path], Best0, Best) :-
    (   Change == lose, ( Best0 = route(I0, J0, Q0) -> Route = route(I, J, Q), ( Q < Q0 -> true ; Q =:= Q0, [I, J] @< [I0, J0] ) ; true ) -> least(Path, Route, Best)
    ;   least(Path, Best0, Best)
    ).
shifted([], _, _, _, _, []).
shifted([route(I, J, Q0)|Routes0], Path, K, L, Q, Routes) :-
    (   I =:= K, J =:= L -> Routes = Rest
    ;   ( memberchk(Change-route(I, J, _), Path) -> ( Change == lose -> Q1 is Q0-Q ; Q1 is Q0+Q ) ; Q1 = Q0 ), Routes = [route(I, J, Q1)|Rest]
    ),
    shifted(Routes0, Path, K, L, Q, Rest).
shipments(I, M, N, Routes, Rows) :-
    ( I > M -> Rows = [] ; Rows = [Row|Rest], shipped(1, N, I, Routes, Row), I1 is I+1, shipments(I1, M, N, Routes, Rest) ).
shipped(J, N, I, Routes, Qs) :-
    ( J > N -> Qs = [] ; ( memberchk(route(I, J, V), Routes) -> Q = V ; Q = 0 ), Qs = [Q|Rest], J1 is J+1, shipped(J1, N, I, Routes, Rest) ).
