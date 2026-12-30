/* Constraints over Boolean variables.
 *
 * A formula is kept as a decision diagram. The node n(Id, I, High, Low) means
 * High if variable I is 1, and Low if it is 0. The variables further down have
 * greater numbers, High and Low differ, and equal nodes have one Id. The leaves
 * have the Id 0 or 1, and a number greater than that of any variable.
 *
 * An atom stands for both truth values. Its number is negative, so atoms come
 * first in a diagram, and a formula can be satisfied if no choice of values for
 * the atoms alone leads to the leaf 0.
 *
 * Constraints that are connected by their variables are one diagram. Each of
 * these variables has the attribute variable(I, Root), and the free variable
 * Root has the attribute conjunction(Vars, F, Parts), with a pair I-X in Vars
 * for each of them. Parts are the single constraints, to show them again. */
:- module(clpb, [ sat/1, taut/2, labeling/1, sat_count/2, weighted_maximum/3, random_labeling/2,
                  op(300, fy, ~), op(500, yfx, #) ]).
:- autoload(library(error), [must_be/2, instantiation_error/1, domain_error/2, type_error/2]).
:- autoload(library(lists), [append/3, last/2, list_to_set/2, member/2, reverse/2]).
:- autoload(library(ordsets), [ord_symdiff/3]).
:- autoload(library(random), [random_between/3]).

:- create_prolog_flag(clpb_monotonic, false, [type(boolean), keep(true)]).
:- create_prolog_flag(clpb_residuals, default, [type(atom), keep(true)]).

sat(E) :- acyclic(E), posted(E).
acyclic(E) :- ( acyclic_term(E) -> true ; domain_error(acyclic_term, E) ).

% The parts of a conjunction are constraints of their own.
posted(E) :-
    (   nonvar(E), E = A*B -> posted(A), posted(B)
    ;   nonvar(E), E = *(Es) -> all_posted(Es)
    ;   occurring(E, Xs, []), conjunctions(Xs, [], Roots, Vars, Fs, Parts0), table(Ns), formula(E, Ns, G),
        ( leaf(G, 1) -> Parts = Parts0 ; numbered(Xs, Pairs, _), Parts = [Pairs-G|Parts0] ),
        all_hold(Fs, G, Ns, F), joined(Roots, Root), settled(Root, Vars, F, Parts, Ns)
    ).
all_posted(Es) :-
    (   var(Es) -> instantiation_error(Es)
    ;   Es = [E|Rest] -> posted(E), all_posted(Rest)
    ;   Es == [] -> true
    ;   type_error(list, Es)
    ).
all_hold([], F, _, F).
all_hold([G|Gs], F0, Ns, F) :- combined(and, F0, G, Ns, F1), all_hold(Gs, F1, Ns, F).

taut(E, T) :-
    acyclic(E), occurring(E, Xs, []), conjunctions(Xs, [], _, _, Fs, _), table(Ns), formula(E, Ns, G), negated(G, Ns, N),
    (   all_hold(Fs, N, Ns, F1), leaf(F1, 0) -> T = 1
    ;   all_hold(Fs, G, Ns, F0), \+ satisfiable(F0) -> T = 0
    ).

% ---- Numbers and conjunctions of variables ---------------------------

% occurring(+E, -Xs, ?Rest): the variables of a formula, in the order in which they get numbers.
occurring(E, Xs, Rest) :-
    (   var(E) -> Xs = [E|Rest]
    ;   compound(E), operands(E, Es) -> all_occurring(Es, Xs, Rest)
    ;   Xs = Rest
    ).
all_occurring(Es, Xs, Rest) :-
    ( nonvar(Es), Es = [E|Es1] -> occurring(E, Xs, Xs1), all_occurring(Es1, Xs1, Rest) ; Xs = Rest ).
operands(v(A), [A]).
operands(~A, [A]).
operands(A+B, [A, B]).
operands(A*B, [A, B]).
operands(A#B, [A, B]).
operands(A^B, [A, B]).
operands(A=:=B, [A, B]).
operands(A=\=B, [A, B]).
operands(A=<B, [A, B]).
operands(A>=B, [B, A]).
operands(A<B, [A, B]).
operands(A>B, [B, A]).
operands(card(_, Es), Es).
operands(+(Es), Es).
operands(*(Es), Es).

% conjunctions(+Xs, +First, -Roots, -Vars, -Fs, -Parts): the conjunctions First and those of the variables
% Xs, with all their variables in order. Variables without one are in a new one.
conjunctions(Xs, First, Roots, Vars, Fs, Parts) :-
    known(Xs, New, News, Roots0), sort(Roots0, Roots1), others(Roots1, First, Roots2),
    ( News == [] -> Roots3 = Roots2 ; leaf(True, 1), put_attr(New, clpb, conjunction(News, True, [])), append(Roots2, [New], Roots3) ),
    append(First, Roots3, Roots), gathered(Roots, [], Vars, Fs, [], Parts).
known([], _, [], []).
known([X|Xs], New, News, Roots) :-
    (   get_attr(X, clpb, variable(_, Root)) -> News = News1, ( Root == New -> Roots = Roots1 ; Roots = [Root|Roots1] )
    ;   next_number(0, 1, I), put_attr(X, clpb, variable(I, New)), News = [I-X|News1], Roots = Roots1
    ),
    known(Xs, New, News1, Roots1).
others([], _, []).
others([R|Rs0], First, Rs) :- ( First = [Root], R == Root -> Rs = Rs1 ; Rs = [R|Rs1] ), others(Rs0, First, Rs1).
% next_number(+Least, +N, -I): the next N numbers begin at I. After
% backtracking they are given anew.
next_number(Least, N, I) :-
    ( nb_current(clpb_number, I0) -> true ; I0 = 0 ), I is max(I0, Least), I1 is I+N, b_setval(clpb_number, I1).

gathered([], Vars, Vars, [], Parts, Parts).
gathered([Root|Roots], Vars0, Vars, [F|Fs], Parts0, Parts) :-
    get_attr(Root, clpb, conjunction(Vars1, F1, Parts1)), append(Parts1, Parts0, Parts2),
    (   merged(Vars0, Vars1, Vars2) -> F = F1
    ;   renumbered(Vars1, Vars0, F1, Root, Vars3, F), put_attr(Root, clpb, conjunction(Vars3, F, Parts1)), append(Vars0, Vars3, Vars2)
    ),
    gathered(Roots, Vars2, Vars, Fs, Parts2, Parts).
% This fails if two variables have the same number.
merged([], Ys, Ys) :- !.
merged(Xs, [], Xs) :- !.
merged([I-X|Xs], [J-Y|Ys], Zs) :-
    (   I < J -> Zs = [I-X|Zs1], merged(Xs, [J-Y|Ys], Zs1)
    ;   I > J, Zs = [J-Y|Zs1], merged([I-X|Xs], Ys, Zs1)
    ).
% Variables and their copies have the same numbers. If a constraint connects
% them, one conjunction gets numbers after those of the other. The order of its
% variables remains, and so does the diagram.
renumbered(Vars0, Before, F0, Root, Vars, F) :-
    last(Before, Last-_), Least is Last+1, length(Vars0, N), next_number(Least, N, I), new_numbers(Vars0, I, Root, Vars, Pairs),
    table(Ns), table(Done), renamed(F0, Pairs, Done, Ns, F).
new_numbers([], _, _, [], []).
new_numbers([I0-X|Vars0], I, Root, [I-X|Vars], [I0-I|Pairs]) :-
    ( proper(I0-X, Root) -> put_attr(X, clpb, variable(I, Root)) ; true ), I1 is I+1, new_numbers(Vars0, I1, Root, Vars, Pairs).
renamed(F, Pairs0, Done, Ns, G) :-
    F = n(Id, I, H, L), from(Pairs0, I, Pairs),
    (   Pairs = [J-K|_]
    ->  entry(Done, 0, Id, 0, G),
        ( nonvar(G) -> true ; ( I =:= J -> I1 = K ; I1 = I ), renamed(H, Pairs, Done, Ns, H1), renamed(L, Pairs, Done, Ns, L1), node(I1, H1, L1, Ns, G) )
    ;   G = F
    ).
% from(+Pairs, +I, -Rest): the pairs whose number is I or greater.
from(Pairs, I, Rest) :- ( Pairs = [J-_|Pairs1], J < I -> from(Pairs1, I, Rest) ; Rest = Pairs ).

joined([], _).
joined([Root|Roots], Root) :- same_root(Roots, Root).
same_root([], _).
same_root([R|Rs], Root) :- del_attr(R, clpb), R = Root, same_root(Rs, Root).

% numbered(+Xs, -Pairs, -Roots): a pair I-X for each free variable, in order. One without a constraint has the number 0.
numbered(Xs, Pairs, Roots) :- numbers(Xs, Pairs0, Roots0), sort(Roots0, Roots), keysort(Pairs0, Pairs1), each_once(Pairs1, Pairs).
numbers([], [], []).
numbers([X|Xs], Pairs, Roots) :-
    (   nonvar(X) -> Pairs = Pairs1, Roots = Roots1
    ;   get_attr(X, clpb, variable(I, Root)) -> Pairs = [I-X|Pairs1], Roots = [Root|Roots1]
    ;   Pairs = [0-X|Pairs1], Roots = Roots1
    ),
    numbers(Xs, Pairs1, Roots1).
each_once([], []).
each_once([I-X|Pairs0], Pairs) :- ( Pairs0 = [_-Y|_], X == Y -> Pairs = Pairs1 ; Pairs = [I-X|Pairs1] ), each_once(Pairs0, Pairs1).

% The number of an atom never changes.
:- dynamic(atom_index/2).
number_of_atom(A, I) :-
    (   atom_index(A, I0) -> I = I0
    ;   with_mutex(clpb, ( atom_index(A, I0) -> I = I0 ; flag(clpb_atom, N, N+1), I is -1-N, assertz(atom_index(A, I)) ))
    ).

% ---- Tables ----------------------------------------------------------

% entry(+Table, +A, +B, +C, ?V): V belongs to three numbers. It is free if they
% are new. A table(N, Size, Buckets) with N entries changes in place, and
% changes back on backtracking.
table(table(0, 16, t([], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []))).
entry(Table, A, B, C, V) :-
    Table = table(N0, Size, Buckets), K is ((A*83492791 xor B*73856093 xor C*19349663) /\ (Size-1))+1, arg(K, Buckets, Bucket),
    (   found(Bucket, A, B, C, V) -> true
    ;   functor(Buckets, t, _), setarg(K, Buckets, [e(A, B, C, V)|Bucket]), N is N0+1, setarg(1, Table, N), ( N > 4*Size, Size < 32768 -> grown(Table) ; true )
    ).
found([e(A1, B1, C1, V1)|Bucket], A, B, C, V) :- ( B1 =:= B, C1 =:= C, A1 =:= A -> V = V1 ; found(Bucket, A, B, C, V) ).
grown(Table) :-
    Table = table(_, Size0, Buckets0), Size is min(4*Size0, 32768), functor(Buckets, t, Size), emptied(Size, Buckets), moved(Size0, Buckets0, Size, Buckets),
    setarg(2, Table, Size), setarg(3, Table, Buckets).
emptied(K, Buckets) :- ( K =:= 0 -> true ; arg(K, Buckets, []), K1 is K-1, emptied(K1, Buckets) ).
moved(K, Buckets0, Size, Buckets) :-
    ( K =:= 0 -> true ; arg(K, Buckets0, Bucket), added(Bucket, Size, Buckets), K1 is K-1, moved(K1, Buckets0, Size, Buckets) ).
added([], _, _).
added([E|Es], Size, Buckets) :-
    E = e(A, B, C, _), K is ((A*83492791 xor B*73856093 xor C*19349663) /\ (Size-1))+1, arg(K, Buckets, Bucket),
    functor(Buckets, t, _), setarg(K, Buckets, [E|Bucket]), added(Es, Size, Buckets).

% ---- Diagrams --------------------------------------------------------

leaf(n(I, 0x1000000000000000, leaf, leaf), I).
literal(I, Ns, F) :- leaf(True, 1), leaf(False, 0), node(I, True, False, Ns, F).
node(I, H, L, Ns, F) :-
    arg(1, H, HId), arg(1, L, LId),
    (   HId =:= LId -> F = H
    ;   entry(Ns, I, HId, LId, F), ( nonvar(F) -> true ; flag(clpb_node, N, N+1), Id is N+2, F = n(Id, I, H, L) )
    ).
% A node whose sides have not changed is not made again.
node_like(F, H, L, Ns, G) :-
    F = n(_, I, H0, L0), arg(1, H, HId), arg(1, L, LId),
    ( arg(1, H0, HId0), HId =:= HId0, arg(1, L0, LId0), LId =:= LId0 -> G = F ; node(I, H, L, Ns, G) ).

% combined(+Operation, +F, +G, +Ns, -R): and, or, xor of two diagrams.
combined(O, F, G, Ns, R) :- table(Done), combined(O, F, G, Done, Ns, R).
combined(O, F, G, Done, Ns, R) :-
    F = n(I, V, F1, F0), G = n(J, W, G1, G0),
    (   simple(O, I, J, F, G, Ns, R) -> true
    ;   ( I < J -> entry(Done, 0, I, J, R) ; entry(Done, 0, J, I, R) ),
        (   nonvar(R) -> true
        ;   V < W -> combined(O, F1, G, Done, Ns, R1), combined(O, F0, G, Done, Ns, R0), node_like(F, R1, R0, Ns, R)
        ;   V > W -> combined(O, F, G1, Done, Ns, R1), combined(O, F, G0, Done, Ns, R0), node_like(G, R1, R0, Ns, R)
        ;   combined(O, F1, G1, Done, Ns, R1), combined(O, F0, G0, Done, Ns, R0), node_like(F, R1, R0, Ns, R)
        )
    ).
simple(and, I, J, F, G, _, R) :- ( I =:= 0 -> R = F ; J =:= 0 -> R = G ; I =:= 1 -> R = G ; J =:= 1 -> R = F ; I =:= J, R = F ).
simple(or, I, J, F, G, _, R) :- ( I =:= 1 -> R = F ; J =:= 1 -> R = G ; I =:= 0 -> R = G ; J =:= 0 -> R = F ; I =:= J, R = F ).
simple(xor, I, J, F, G, Ns, R) :- ( I =:= 0 -> R = G ; J =:= 0 -> R = F ; I =:= 1 -> negated(G, Ns, R) ; J =:= 1 -> negated(F, Ns, R) ; I =:= J, leaf(R, 0) ).
% The negation of a node is remembered with the nodes. As its third number is -1, no node has the same place.
negated(F, Ns, G) :-
    F = n(Id, I, H, L),
    (   Id =< 1 -> J is 1-Id, leaf(G, J)
    ;   entry(Ns, 0, Id, -1, G),
        ( nonvar(G) -> true ; negated(H, Ns, H1), negated(L, Ns, L1), node(I, H1, L1, Ns, G), arg(1, G, J), entry(Ns, 0, J, -1, F) )
    ).
% choice(+C, +H, +L, +Ns, -F): H if C holds, and L if not.
choice(C, H, L, Ns, F) :-
    (   C = n(_, I, C1, C0), leaf(C1, 1), leaf(C0, 0), arg(2, H, HI), I < HI, arg(2, L, LI), I < LI -> node(I, H, L, Ns, F)
    ;   combined(xor, H, L, Ns, F1), combined(and, C, F1, Ns, F2), combined(xor, L, F2, Ns, F)
    ).

% restricted(+F, +Values, +Ns, -G): the variables have the Values I-B.
restricted(F, Values, Ns, G) :- table(Done), restricted(F, Values, Done, Ns, G).
restricted(F, Values0, Done, Ns, G) :-
    F = n(Id, I, H, L), from(Values0, I, Values),
    (   Values = [J-B|Values1]
    ->  (   I =:= J -> ( B =:= 1 -> restricted(H, Values1, Done, Ns, G) ; restricted(L, Values1, Done, Ns, G) )
        ;   entry(Done, 0, Id, 0, G),
            ( nonvar(G) -> true ; restricted(H, Values, Done, Ns, H1), restricted(L, Values, Done, Ns, L1), node_like(F, H1, L1, Ns, G) )
        )
    ;   G = F
    ).
% without(+F, +Vars, +Ns, -G): F for some values of the variables I-_.
without(F, Vars, Ns, G) :- ( Vars == [] -> G = F ; table(Done), without(F, Vars, Done, Ns, G) ).
without(F, Vars0, Done, Ns, G) :-
    F = n(Id, I, H, L), from(Vars0, I, Vars),
    (   Vars = [J-_|Vars1]
    ->  entry(Done, 0, Id, 0, G),
        (   nonvar(G) -> true
        ;   I =:= J -> without(H, Vars1, Done, Ns, H1), without(L, Vars1, Done, Ns, L1), combined(or, H1, L1, Ns, G)
        ;   without(H, Vars, Done, Ns, H1), without(L, Vars, Done, Ns, L1), node_like(F, H1, L1, Ns, G)
        )
    ;   G = F
    ).
satisfiable(F) :- table(Done), satisfiable(F, Done).
satisfiable(F, Done) :-
    F = n(Id, I, H, L), Id =\= 0,
    (   I >= 0 -> true
    ;   entry(Done, 0, Id, 0, Seen), ( nonvar(Seen) -> true ; Seen = yes, satisfiable(H, Done), satisfiable(L, Done) )
    ).
for_all_atoms(F, Ns, G) :- table(Done), for_all_atoms(F, Done, Ns, G).
for_all_atoms(F, Done, Ns, G) :-
    F = n(Id, I, H, L),
    (   I >= 0 -> G = F
    ;   entry(Done, 0, Id, 0, G),
        ( nonvar(G) -> true ; for_all_atoms(H, Done, Ns, H1), for_all_atoms(L, Done, Ns, L1), combined(and, H1, L1, Ns, G) )
    ).

% ---- Formulas --------------------------------------------------------

% diagram(+E, +Whole, +Ns, -F): the variables of E have numbers. Whole is what an error mentions. If it is
% monotonic(_), a free variable is no formula, only v(X) is.
formula(E, Ns, F) :- ( current_prolog_flag(clpb_monotonic, true) -> diagram(E, monotonic(E), Ns, F) ; diagram(E, whole(E), Ns, F) ).
diagram(E, Whole, Ns, F) :-
    (   var(E) -> ( Whole = whole(_) -> variable(E, Ns, F) ; instantiation_error(E) )
    ;   E == 0 -> leaf(F, 0)
    ;   E == 1 -> leaf(F, 1)
    ;   atom(E) -> number_of_atom(E, I), literal(I, Ns, F)
    ;   compound(E), operation(E, Whole, Ns, F) -> true
    ;   arg(1, Whole, E1), copy_term_nat(E1, E2), domain_error(clpb_expr, E2)
    ).
variable(X, Ns, F) :- get_attr(X, clpb, variable(I, _)), literal(I, Ns, F).
diagrams([], _, _, []).
diagrams([E|Es], Whole, Ns, [F|Fs]) :- diagram(E, Whole, Ns, F), diagrams(Es, Whole, Ns, Fs).
% A variable can have become 0, 1 or an atom.
operation(v(X), Whole, Ns, F) :- ( var(X) -> variable(X, Ns, F) ; atomic(X), diagram(X, Whole, Ns, F) ).
operation(~A, Whole, Ns, F) :- diagram(A, Whole, Ns, F1), negated(F1, Ns, F).
operation(A+B, Whole, Ns, F) :- chain(A, +, [B], Es), operations(Es, or, Whole, Ns, F).
operation(A*B, Whole, Ns, F) :- chain(A, *, [B], Es), operations(Es, and, Whole, Ns, F).
operation(A#B, Whole, Ns, F) :- chain(A, #, [B], Es), operations(Es, xor, Whole, Ns, F).
operation(A=\=B, Whole, Ns, F) :- operation(xor, A, B, Whole, Ns, F).
operation(A=:=B, Whole, Ns, F) :- operation(xor, ~A, B, Whole, Ns, F).
operation(A=<B, Whole, Ns, F) :- operation(or, ~A, B, Whole, Ns, F).
operation(A>=B, Whole, Ns, F) :- operation(or, A, ~B, Whole, Ns, F).
operation(A<B, Whole, Ns, F) :- operation(and, ~A, B, Whole, Ns, F).
operation(A>B, Whole, Ns, F) :- operation(and, A, ~B, Whole, Ns, F).
operation(X^A, Whole, Ns, F) :- var(X), get_attr(X, clpb, variable(I, _)), diagram(A, Whole, Ns, F1), without(F1, [I-X], Ns, F).
operation(+(Es), Whole, Ns, F) :- must_be(list, Es), operations(Es, or, Whole, Ns, F).
operation(*(Es), Whole, Ns, F) :- must_be(list, Es), operations(Es, and, Whole, Ns, F).
operation(card(Is, Es), Whole, Ns, F) :-
    must_be(list(ground), Is), must_be(list, Es), ranges(Is), diagrams(Es, Whole, Ns, Fs), length(Fs, N), allowed(0, N, Is, Row),
    reverse(Fs, Gs), counted(Gs, Row, Ns, F).
operation(O, A, B, Whole, Ns, F) :- diagram(A, Whole, Ns, F1), diagram(B, Whole, Ns, F2), combined(O, F1, F2, Ns, F).
% The last formula is the first to be combined, as its variables come last in the diagram.
chain(E, O, Es0, Es) :- ( compound(E), E =.. [O, A, B] -> chain(A, O, [B|Es0], Es) ; Es = [E|Es0] ).
operations(Es, O, Whole, Ns, F) :- diagrams(Es, Whole, Ns, Fs), reverse(Fs, Gs), ( O == and -> leaf(G, 1) ; leaf(G, 0) ), folded(Gs, O, G, Ns, F).
folded([], _, F, _, F).
folded([G|Gs], O, F0, Ns, F) :- combined(O, G, F0, Ns, F1), folded(Gs, O, F1, Ns, F).

% The last row says for each number of true formulas if it is allowed. The row
% before formula G says the same when the value of G is not known yet.
ranges([]).
ranges([I|Is]) :- ( I = Low-High -> must_be(integer, Low), must_be(integer, High) ; true ), ranges(Is).
allowed(J, N, Is, Row) :-
    (   J > N -> Row = []
    ;   ( member(I, Is), ( I = Low-High -> Low =< J, J =< High ; I == J ) -> leaf(F, 1) ; leaf(F, 0) ),
        Row = [F|Row1], J1 is J+1, allowed(J1, N, Is, Row1)
    ).
counted([], [F], _, F).
counted([G|Gs], Row0, Ns, F) :- row_before(Row0, G, Ns, Row), counted(Gs, Row, Ns, F).
row_before([L|Row0], G, Ns, Row) :- ( Row0 = [H|_] -> choice(G, H, L, Ns, F), Row = [F|Row1], row_before(Row0, G, Ns, Row1) ; Row = [] ).

% ---- Consequences ----------------------------------------------------

% settled(+Root, +Vars, +F, +Parts, +Ns): the variables satisfy F. One that has
% the same value in all solutions gets it. One that always has the value of
% another variable or of an atom becomes the same.
settled(Root, Vars0, F0, Parts0, Ns) :-
    satisfiable(F0), arg(2, F0, I), facts(F0, Facts), outline(Facts, I, Vars0, Known, Open), equal(Open, F0, Equal),
    append(Known, Equal, Gone0), keysort(Gone0, Gone), without(F0, Gone, Ns, F1), remaining(Vars0, Gone, Vars1),
    ( I < 0 -> functions(Open, Root, Vars1, F1, Ns, Ys, Vars, F) ; Ys = [], Vars = Vars1, F = F1 ),
    ( Ys == [] -> Parts = Parts0 ; Parts = [Vars-F] ), stored(Vars, F, Parts, Root),
    released(Gone, Root, Xs, Ts), Xs = Ts, same_functions(Ys, Ns).
stored(Vars, F, Parts, Root) :- ( Vars == [] -> del_attr(Root, clpb) ; put_attr(Root, clpb, conjunction(Vars, F, Parts)) ).
% remaining(+Vars, +Gone, -Rest)
remaining(Vars0, Gone, Vars) :-
    (   ( Gone == [] ; Vars0 == [] ) -> Vars = Vars0
    ;   Vars0 = [I-X|Vars1], Gone = [J-_|Gone1],
        ( I < J -> Vars = [I-X|Vars2], remaining(Vars1, Gone, Vars2) ; I =:= J -> remaining(Vars1, Gone1, Vars) ; remaining(Vars0, Gone1, Vars) )
    ).
released([], _, [], []).
released([I-same(X, T)|Gone], Root, [X|Xs], [T|Ts]) :-
    ( proper(I-X, Root) -> del_attr(X, clpb) ; true ), released(Gone, Root, Xs, Ts).
% A variable that has been bound has another attribute, or none.
proper(I-X, Root) :- var(X), get_attr(X, clpb, variable(J, R)), J =:= I, R == Root.

% functions(+Open, +Root, +Vars, +F, +Ns, -Ys, -Vars1, -F1): a variable that depends on nothing but atoms leaves the
% others and becomes a conjunction of its own. So what is computed from atoms stays as small as it can be.
functions([], _, Vars, F, _, [], Vars, F).
functions([open(J, Y, B)|Open], Root, Vars0, F0, Ns, Ys, Vars, F) :-
    (   B == depends, proper(J-Y, Root), remaining(Vars0, [J-Y], Others), without(F0, Others, Ns, G), function(J-Y, G)
    ->  put_attr(R, clpb, conjunction([J-Y], G, [[J-Y]-G])), put_attr(Y, clpb, variable(J, R)), Ys = [Y|Ys1], Vars1 = Others, without(F0, [J-Y], Ns, F1)
    ;   Ys = Ys1, Vars1 = Vars0, F1 = F0
    ),
    functions(Open, Root, Vars1, F1, Ns, Ys1, Vars, F).
function(J-Y, G) :- arg(2, G, I), facts(G, Facts), outline(Facts, I, [J-Y], _, Open), last(Open, open(J, _, depends)).
% Two such variables can be the same function without being connected.
same_functions([], _).
same_functions([Y|Ys], Ns) :-
    ( nb_current(clpb_functions, Xs) -> true ; Xs = [] ),
    ( value_one(Y, Ns, G) -> ( member(X, Xs), X \== Y, value_one(X, Ns, F), combined(xor, F, G, Ns, D), leaf(D, 0) -> Y = X ; b_setval(clpb_functions, [Y|Xs]) ) ; true ),
    same_functions(Ys, Ns).
% value_one(+X, +Ns, -G): the atoms satisfy G if X is 1.
value_one(X, Ns, G) :- var(X), get_attr(X, clpb, variable(I, Root)), get_attr(Root, clpb, conjunction([J-Y], F, _)), I =:= J, X == Y, restricted(F, [I-1], Ns, G).

% facts(+F, -Facts): a pair I-to(B, J) for each node, in order. B is 0 or 1 if
% variable I must have this value there. J is the greatest that follows.
facts(F, Facts) :- table(Done), facts(F, Done, Facts0, []), keysort(Facts0, Facts).
facts(F, Done, Facts, Rest) :-
    F = n(Id, I, H, L),
    (   Id =< 1 -> Facts = Rest
    ;   entry(Done, 0, Id, 0, Seen),
        (   nonvar(Seen) -> Facts = Rest
        ;   Seen = yes, H = n(HId, HI, _, _), L = n(LId, LI, _, _),
            ( HId =:= 0 -> B = 0, J = LI ; LId =:= 0 -> B = 1, J = HI ; B = any, J is max(HI, LI) ),
            Facts = [I-to(B, J)|Facts1], facts(H, Done, Facts1, Facts2), facts(L, Done, Facts2, Rest)
        )
    ).
% outline(+Facts, +Reached, +Vars, -Known, -Open): only a variable on all paths
% can have a fixed value, so none before Reached. If each node leaves one value,
% but not all the same, the value depends on the variables before.
outline([], _, _, [], []).
outline([I-to(B0, J0)|Facts0], Reached0, Vars0, Known, Open) :-
    one_variable(Facts0, I, B0, J0, Facts, B, J), Reached is max(Reached0, J),
    ( I < 0 -> atom_index(X, I), Vars = Vars0 ; from(Vars0, I, [_-X|Vars]) ),
    (   ( Reached0 > I ; I >= 0, nonvar(X) ) -> Known = Known1, Open = Open1
    ;   integer(B) -> Known = [I-same(X, B)|Known1], Open = Open1
    ;   Known = Known1, Open = [open(I, X, B)|Open1]
    ),
    outline(Facts, Reached, Vars, Known1, Open1).
one_variable(Facts0, I, B0, J0, Facts, B, J) :-
    (   Facts0 = [I1-to(B1, J1)|Facts1], I1 =:= I
    ->  ( B0 == B1 -> B2 = B0 ; ( B0 == any ; B1 == any ) -> B2 = any ; B2 = depends ), J2 is max(J0, J1),
        one_variable(Facts1, I, B2, J2, Facts, B, J)
    ;   Facts = Facts0, B = B0, J = J0
    ).

% equal(+Open, +F, -Equal): some solutions show which variables differ. For two that have the same mark after that,
% another solution is looked for.
equal(Open, F, Equal) :-
    (   member(open(_, _, depends), Open)
    ->  zeros(Open, Marks0), sampled(12, F, Open, Marks0, Marks), marked(Marks, Open, Pairs0), keysort(Pairs0, Pairs), equal(Pairs, none, [], F, Equal)
    ;   Equal = []
    ).
zeros([], []).
zeros([_|Xs], [0|Zeros]) :- zeros(Xs, Zeros).
marked([], [], []).
marked([M|Ms], [X|Xs], [M-X|Pairs]) :- marked(Ms, Xs, Pairs).
sampled(N, F, Open, Ms0, Ms) :-
    ( N =:= 0 -> Ms = Ms0 ; Seed is N*7368787, sample(F, Open, Ms0, Seed, Ms1), N1 is N-1, sampled(N1, F, Open, Ms1, Ms) ).
sample(F, Open, Ms0, Seed0, Ms) :-
    (   Open = [open(J, _, _)|Open1]
    ->  F = n(_, I, H, L), Seed is (Seed0*1103515245+12345) /\ 0x7fffffff,
        ( leaf(H, 0) -> B = 0 ; leaf(L, 0) -> B = 1 ; B is (Seed >> 16) /\ 1 ), ( B =:= 1 -> G = H ; G = L ),
        ( I =:= J -> Ms0 = [M0|Ms1], M is 2*M0+B, Ms = [M|Ms2], sample(G, Open1, Ms1, Seed, Ms2) ; sample(G, Open, Ms0, Seed, Ms) )
    ;   Ms = []
    ).
equal([], _, _, _, []).
equal([M-open(J, Y, B)|Pairs], M0, Xs0, F, Equal) :-
    ( M == M0 -> Xs = Xs0 ; Xs = [] ),
    (   B == depends, member(I-X, Xs), always_equal(I, J, F) -> Equal = [J-same(Y, X)|Equal1], Xs1 = Xs
    ;   Equal = Equal1, append(Xs, [J-Y], Xs1)
    ),
    equal(Pairs, M, Xs1, F, Equal1).
always_equal(I, J, F) :- table(Done), different(F, I, J, Done, no).
% different(+F, +I, +J, +Done, -R): R is `yes' if a solution of F has different values for the variables I and J, else `no'.
% Both are on all paths, first I and then J.
different(F, I, J, Done, R) :-
    F = n(Id, K, H, L),
    (   Id =:= 0 -> R = no
    ;   entry(Done, 2, Id, 0, R0),
        (   nonvar(R0) -> true
        ;   K =:= I -> can_have(H, J, 0, Done, R1), ( R1 == yes -> R0 = yes ; can_have(L, J, 1, Done, R0) )
        ;   different(H, I, J, Done, R1), ( R1 == yes -> R0 = yes ; different(L, I, J, Done, R0) )
        ),
        R = R0
    ).
can_have(F, J, B, Done, R) :-
    F = n(Id, K, H, L),
    (   Id =:= 0 -> R = no
    ;   K =:= J -> ( B =:= 1 -> G = H ; G = L ), ( leaf(G, 0) -> R = no ; R = yes )
    ;   entry(Done, B, Id, 0, R), ( nonvar(R) -> true ; can_have(H, J, B, Done, R1), ( R1 == yes -> R = yes ; can_have(L, J, B, Done, R) ) )
    ).

% ---- Unification -----------------------------------------------------

% To bind X to T is the constraint X =:= T. All variables of the conjunction that are bound by now are treated at once.
attr_unify_hook(variable(_, Root), _) :- bound(Root).
bound(Root) :-
    (   get_attr(Root, clpb, conjunction(Vars0, F0, Parts)), bound(Vars0, Root, Vars, Values, Terms), ( Values = [_|_] ; Terms = [_|_] )
    ->  table(Ns), restricted(F0, Values, Ns, F),
        (   Terms = [I-T|_] -> put_attr(Root, clpb, conjunction(Vars, F, Parts)), equated(I, T, Root), bound(Root)
        ;   settled(Root, Vars, F, Parts, Ns)
        )
    ;   true
    ).
bound([], _, [], [], []).
bound([I-T|Vars0], Root, Vars, Values, Terms) :-
    (   ( T == 0 ; T == 1 ) -> Vars = Vars1, Values = [I-T|Values1], Terms = Terms1
    ;   Vars = [I-T|Vars1], Values = Values1,
        (   proper(I-T, Root) -> Terms = Terms1
        ;   var(T), \+ get_attr(T, clpb, _) -> put_attr(T, clpb, variable(I, Root)), Terms = Terms1
        ;   Terms = [I-T|Terms1]
        )
    ),
    bound(Vars0, Root, Vars1, Values1, Terms1).
equated(I, T, Root) :-
    (   compound(T), \+ acyclic_term(T) -> domain_error(acyclic_term, T)
    ;   compound(T), current_prolog_flag(clpb_monotonic, true) -> domain_error(clpb_expr, v(T))
    ;   occurring(T, Xs, []), conjunctions(Xs, [Root], Roots, Vars0, Fs, Parts), table(Ns), diagram(T, whole(T), Ns, G),
        literal(I, Ns, X), negated(X, Ns, N), combined(xor, N, G, Ns, F0), all_hold(Fs, F0, Ns, F1),
        without(F1, [I-T], Ns, F), remaining(Vars0, [I-T], Vars), joined(Roots, _), settled(Root, Vars, F, Parts, Ns)
    ).

% ---- Enumeration -----------------------------------------------------

% The variables get their values in the order of their numbers, which is that of their first occurrence.
labeling(Xs) :- must_be(list, Xs), booleans(Xs), numbered(Xs, Pairs, Roots), labeled(Pairs), all_settled(Roots).
booleans([]).
booleans([X|Xs]) :- ( ( var(X) ; X == 0 ; X == 1 ) -> booleans(Xs) ; domain_error(clpb_variable, X) ).
labeled([]).
labeled([_-X|Pairs]) :-
    (   nonvar(X) -> true
    ;   get_attr(X, clpb, variable(I, Root))
    ->  get_attr(Root, clpb, conjunction(Vars, F, Parts)), table(Ns), possible(F, I, 0, Ns, F0), possible(F, I, 1, Ns, F1),
        ( leaf(F0, 0) -> B = 1, G = F1 ; leaf(F1, 0) -> B = 0, G = F0 ; B = 0, G = F0 ; B = 1, G = F1 ),
        \+ leaf(G, 0), given(X, B, I, Root, Vars, G, Parts)
    ;   X = 0
    ;   X = 1
    ),
    labeled(Pairs).
% possible(+F, +I, +B, +Ns, -G): what remains of F, or the leaf 0 if B is not possible.
possible(F, I, B, Ns, G) :- restricted(F, [I-B], Ns, G0), ( satisfiable(G0) -> G = G0 ; leaf(G, 0) ).
% The consequences for other variables wait for all_settled/1.
given(X, B, I, Root, Vars0, F, Parts) :- remaining(Vars0, [I-X], Vars), stored(Vars, F, Parts, Root), del_attr(X, clpb), X = B.
all_given([]).
all_given([X-B|Values]) :-
    get_attr(X, clpb, variable(I, Root)), get_attr(Root, clpb, conjunction(Vars, F0, Parts)), table(Ns),
    restricted(F0, [I-B], Ns, F), given(X, B, I, Root, Vars, F, Parts), all_given(Values).
all_settled([]).
all_settled([Root|Roots]) :-
    ( get_attr(Root, clpb, conjunction(Vars, F, Parts)) -> table(Ns), settled(Root, Vars, F, Parts, Ns) ; true ), all_settled(Roots).

% ---- Counting and optimization ---------------------------------------

sat_count(E, Count) :- acyclic(E), findall(N, solutions(E, N), [N]), Count = N.
solutions(E, N) :-
    occurring(E, Xs, []), conjunctions(Xs, [], Roots, _, _, _), table(Ns), formula(E, Ns, G), numbered(Xs, Pairs, _), facts(G, Facts),
    solutions(Roots, Facts, Pairs, G, [], Ns, 1, N).
% A conjunction that shares no variable with the formula has solutions of its own.
solutions([], _, Pairs, F, Vars, Ns, N0, N) :- number_of_solutions(F, Vars, Pairs, Ns, N1), N is N0*N1.
solutions([Root|Roots], Facts, Pairs, F0, Vars0, Ns, N0, N) :-
    get_attr(Root, clpb, conjunction(Vars1, F1, _)),
    (   common(Vars1, Facts) -> merged(Vars0, Vars1, Vars), combined(and, F0, F1, Ns, F), solutions(Roots, Facts, Pairs, F, Vars, Ns, N0, N)
    ;   number_of_solutions(F1, Vars1, Pairs, Ns, N1), N2 is N0*N1, solutions(Roots, Facts, Pairs, F0, Vars0, Ns, N2, N)
    ).
common([I-_|Vars], Facts0) :- from(Facts0, I, Facts), Facts = [J-_|_], ( I =:= J -> true ; common(Vars, Facts) ).
number_of_solutions(F0, Vars, Pairs, Ns, N) :-
    asked(Vars, Pairs, Asked, Others), seen(F0, Others, Ns, F), length(Asked, K), All is 1 << K, table(Done), count(F, All, Done, N).
% asked(+Vars, +Pairs, -Asked, -Others): which of the Pairs belong to Vars, and the rest of Vars.
asked([], _, [], []).
asked([I-X|Vars], Pairs0, Asked, Others) :-
    from(Pairs0, I, Pairs), ( Pairs = [J-T|_], I =:= J -> Asked = [I-T|Asked1], Others = Others1 ; Asked = Asked1, Others = [I-X|Others1] ),
    asked(Vars, Pairs, Asked1, Others1).
% seen(+F, +Others, +Ns, -G): F for some values of the Others, and for all atoms.
seen(F0, Others, Ns, F) :- without(F0, Others, Ns, F1), for_all_atoms(F1, Ns, F).
% count(+F, +All, +Done, -N): All is the number of assignments. A node has half of the solutions of each side.
count(F, All, Done, N) :-
    F = n(Id, _, H, L),
    (   Id =:= 0 -> N = 0
    ;   Id =:= 1 -> N = All
    ;   entry(Done, 0, Id, 0, N), ( nonvar(N) -> true ; count(H, All, Done, N1), count(L, All, Done, N0), N is (N1+N0) >> 1 )
    ).

% Each conjunction contributes its own optimum.
weighted_maximum(Weights, Xs, Maximum) :-
    must_be(list(integer), Weights), must_be(list(var), Xs), conjunctions(Xs, [], Roots, _, _, _), weighted(Weights, Xs, Pairs0),
    keysort(Pairs0, Pairs1), summed(Pairs1, Pairs), table(Ns), optima(Roots, Pairs, Ns, 0, Maximum, Optima),
    chosen(Pairs, Optima, Values), all_given(Values), all_settled(Roots).
weighted([], [], []).
weighted([W|Ws], [X|Xs], [I-w(X, W)|Pairs]) :- get_attr(X, clpb, variable(I, _)), weighted(Ws, Xs, Pairs).
summed([], []).
summed([I-w(X, V)|Pairs0], Pairs) :-
    ( Pairs0 = [J-w(_, W)|Pairs1], I =:= J -> U is V+W, summed([I-w(X, U)|Pairs1], Pairs) ; Pairs = [I-w(X, V)|Pairs2], summed(Pairs0, Pairs2) ).
optima([], _, _, Maximum, Maximum, []).
optima([Root|Roots], Pairs, Ns, Sum0, Maximum, [Own-G|Optima]) :-
    get_attr(Root, clpb, conjunction(Vars, F0, _)), asked(Vars, Pairs, Own, Others), seen(F0, Others, Ns, F),
    table(Done), optimum(F, Own, Done, Ns, Best), Best = best(V, G), Sum is Sum0+V, optima(Roots, Pairs, Ns, Sum, Maximum, Optima).
% optimum(+F, +Pairs, +Done, +Ns, -Best): the greatest sum of weights, and the solutions that have it.
optimum(F, Pairs, Done, Ns, Best) :-
    F = n(Id, I, H, L),
    (   Id =:= 0 -> Best = none
    ;   Pairs = [J-w(_, W)|Pairs1]
    ->  entry(Done, 0, Id, J, Best),
        (   nonvar(Best) -> true
        ;   ( I =:= J -> F1 = H, F0 = L ; F1 = F, F0 = F ), optimum(F1, Pairs1, Done, Ns, Best1), optimum(F0, Pairs1, Done, Ns, Best0),
            better(Best1, Best0, J, W, Ns, Best)
        )
    ;   Best = best(0, F)
    ).
better(Best1, Best0, I, W, Ns, Best) :-
    leaf(False, 0),
    (   Best1 = best(V1, G1)
    ->  V is V1+W,
        (   Best0 = best(V0, G0), V0 >= V -> ( V0 =:= V -> node(I, G1, G0, Ns, G) ; node(I, False, G0, Ns, G) ), Best = best(V0, G)
        ;   node(I, G1, False, Ns, G), Best = best(V, G)
        )
    ;   Best0 = best(V0, G0) -> node(I, False, G0, Ns, G), Best = best(V0, G)
    ;   Best = none
    ).
% chosen(+Pairs, +Optima, -Values): the variables in order. One of the Optima has it first.
chosen([], _, []).
chosen([I-w(X, _)|Pairs], Optima0, [X-B|Values]) :-
    first_in(Optima0, I, F, G, Optima), F = n(_, J, H, L),
    (   J =\= I -> G = F, ( B = 0 ; B = 1 )
    ;   leaf(H, 0) -> B = 0, G = L
    ;   leaf(L, 0) -> B = 1, G = H
    ;   B = 0, G = L
    ;   B = 1, G = H
    ),
    chosen(Pairs, Optima, Values).
first_in([Own-F0|Optima0], I, F, G, Optima) :-
    ( Own = [J-_|Own1], I =:= J -> F = F0, Optima = [Own1-G|Optima0] ; Optima = [Own-F0|Optima1], first_in(Optima0, I, F, G, Optima1) ).

random_labeling(Seed, Xs) :-
    must_be(list, Xs), ( var(Seed) -> instantiation_error(Seed) ; integer(Seed) -> set_random(seed(Seed)) ; type_error(seed, Seed) ),
    free(Xs, Vs), conjunctions(Vs, [], Roots, _, _, _), numbered(Vs, Pairs, _), table(Ns),
    random_values(Roots, Pairs, Ns, Values), all_given(Values), all_settled(Roots).
free([], []).
free([X|Xs], Vs) :- ( var(X) -> Vs = [X|Vs1] ; Vs = Vs1 ), free(Xs, Vs1).
random_values([], _, _, []).
random_values([Root|Roots], Pairs, Ns, Values) :-
    get_attr(Root, clpb, conjunction(Vars, F0, _)), asked(Vars, Pairs, Asked, Others), seen(F0, Others, Ns, F), \+ leaf(F, 0),
    length(Asked, K), All is 1 << K, table(Done), random_path(Asked, F, All, Done, Values, Values1), random_values(Roots, Pairs, Ns, Values1).
random_path([], _, _, _, Values, Values).
random_path([I-X|Vars], F, All, Done, [X-B|Values], Rest) :-
    F = n(_, J, H, L), ( I =:= J -> G1 = H, G0 = L ; G1 = F, G0 = F ), count(G1, All, Done, N1), count(G0, All, Done, N0), N is N1+N0,
    random_between(1, N, R), ( R =< N1 -> B = 1, G = G1 ; B = 0, G = G0 ), random_path(Vars, G, All, Done, Values, Rest).

% ---- Residual goals --------------------------------------------------

% The first variable of a conjunction shows it.
attribute_goals(X) -->
    (   { get_attr(X, clpb, variable(_, Root)), get_attr(Root, clpb, conjunction(Vars, F, Parts)), Vars = [_-Y|_], X == Y }
    ->  { shown(Vars, F, Parts, Goals) }, each(Goals)
    ;   []
    ).
each([]) --> [].
each([E|Es]) --> [clpb:E], each(Es).
shown(Vars, F, Parts, Goals) :-
    table(Ns),
    (   current_prolog_flag(clpb_residuals, bdd)
    ->  facts(F, Facts), table(Done), listed(F, Vars, Done, 0, _, _, Nodes, []), ( Nodes == [] -> Goals = Goals1 ; Goals = ['$clpb_bdd'(Nodes)|Goals1] )
    ;   now(Parts, Ns, [], Fs), written(Fs, Ns, Ps0), list_to_set(Ps0, Ps),
        equations(Ps, Vars, Goals, Goals1), mentioned(Ps, Facts)
    ),
    unconstrained(Vars, Facts, Goals1).
unconstrained([], _, []).
unconstrained([I-X|Vars], Facts0, Goals) :-
    from(Facts0, I, Facts), ( Facts = [J-_|_], I =:= J -> Goals = Goals1 ; shown_variable(X, V), Goals = [sat(V=:=V)|Goals1] ),
    unconstrained(Vars, Facts, Goals1).
shown_variable(X, V) :- ( current_prolog_flag(clpb_monotonic, true) -> V = v(X) ; V = X ).

% now(+Parts, +Ns, +Fs0, -Fs): the constraints with what their variables have become. The latest one is the first of Parts.
now([], _, Fs, Fs).
now([Pairs-G|Parts], Ns, Fs0, Fs) :- table(Done), now(G, Pairs, Done, Ns, F), now(Parts, Ns, [F|Fs0], Fs).
now(G, Pairs0, Done, Ns, F) :-
    G = n(Id, I, H, L),
    (   Id =< 1 -> F = G
    ;   entry(Done, 0, Id, 0, F),
        (   nonvar(F) -> true
        ;   from(Pairs0, I, Pairs), now(H, Pairs, Done, Ns, F1), now(L, Pairs, Done, Ns, F0),
            ( I < 0 -> literal(I, Ns, C) ; Pairs = [_-X|_], diagram(X, whole(X), Ns, C) ), choice(C, F1, F0, Ns, F)
        )
    ).

% written(+Fs, +Ns, -Ps): each F as a polynomial, or as several ones if these are shorter together. Either can be
% exponentially longer than the other, so both are tried with a limit that grows.
written([], _, []).
written([F|Fs], Ns, Ps) :-
    ( leaf(F, 1) -> Ps = Ps1 ; facts(F, Facts), variables(Facts, Vars), written(16, F, Vars, Ns, Ps0), append(Ps0, Ps1, Ps) ), written(Fs, Ns, Ps1).
written(Limit, F, Vars, Ns, Ps) :-
    table(Done), ( polynomial(F, Done, Limit, P) -> factors([P], 0, N) ; N = none ), ( split(Vars, F, Ns, Limit, Ps1) -> factors(Ps1, 0, N1) ; N1 = none ),
    (   integer(N), ( N1 == none ; N < N1 ) -> Ps = [P]
    ;   integer(N1) -> Ps = Ps1
    ;   Limit1 is 4*Limit, written(Limit1, F, Vars, Ns, Ps)
    ).
variables([], []).
variables([I-_|Facts], Vars) :- ( ( I < 0 ; Facts = [J-_|_], I =:= J ) -> Vars = Vars1 ; Vars = [I-_|Vars1] ), variables(Facts, Vars1).
factors([], N, N).
factors([P|Ps], N0, N) :- in_products(P, Is, []), length(Is, N1), N2 is N0+N1, factors(Ps, N2, N).
in_products([], Is, Is).
in_products([M|Ms], Is, Rest) :- append(M, Is1, Is), in_products(Ms, Is1, Rest).
mentioned(Ps, Facts) :- mentioned(Ps, Pairs, []), keysort(Pairs, Facts).
mentioned([], Pairs, Pairs).
mentioned([P|Ps], Pairs, Rest) :- in_products(P, Is, []), as_pairs(Is, Pairs, Pairs1), mentioned(Ps, Pairs1, Rest).
as_pairs([], Pairs, Pairs).
as_pairs([I|Is], [I-yes|Pairs], Rest) :- as_pairs(Is, Pairs, Rest).

% split(+Vars, +F, +Ns, +Limit, -Ps): F is a conjunction of one polynomial for each variable, which only mentions this
% variable and later ones. What holds for the later ones alone is left to them, and may be used to make this one simpler.
split([], _, _, _, []).
split([V|Vars], F0, Ns, Limit, Ps) :-
    without(F0, [V], Ns, F), table(Done), simplified(F0, F, Done, Ns, G), table(Done1), polynomial(G, Done1, Limit, P),
    ( P = [[]] -> Ps = Ps1 ; Ps = [P|Ps1] ), split(Vars, F, Ns, Limit, Ps1).
% simplified(+F, +C, +Done, +Ns, -G): G is F wherever C holds.
simplified(F, C, Done, Ns, G) :-
    F = n(I, V, F1, F0), C = n(J, W, C1, C0),
    (   ( I =< 1 ; J =:= 1 ) -> G = F
    ;   entry(Done, 0, I, J, G),
        (   nonvar(G) -> true
        ;   W < V -> combined(or, C1, C0, Ns, D), simplified(F, D, Done, Ns, G)
        ;   ( V =:= W -> D1 = C1, D0 = C0 ; D1 = C, D0 = C ),
            (   leaf(D1, 0) -> simplified(F0, D0, Done, Ns, G)
            ;   leaf(D0, 0) -> simplified(F1, D1, Done, Ns, G)
            ;   simplified(F1, D1, Done, Ns, G1), simplified(F0, D0, Done, Ns, G0), node_like(F, G1, G0, Ns, G)
            )
        )
    ).
% polynomial(+F, +Done, +Limit, -P): F as an exclusive or of products, at most Limit of them. A product is the list
% of its variables, and [] is 1. With the sides H and L, F is L # X*(H#L).
polynomial(F, Done, Limit, P) :-
    F = n(Id, I, H, L),
    (   Id =:= 0 -> P = []
    ;   Id =:= 1 -> P = [[]]
    ;   entry(Done, 0, Id, 0, P),
        (   nonvar(P) -> true
        ;   polynomial(H, Done, Limit, P1), polynomial(L, Done, Limit, P0), ord_symdiff(P1, P0, P2), times(P2, I, P3),
            ( P0 = [[]|P4] -> P = [[]|P5], append(P3, P4, P5) ; append(P3, P0, P) ), length(P, N), N =< Limit
        )
    ).
times([], _, []).
times([M|Ms], I, [[I|M]|Ns]) :- times(Ms, I, Ns).

% If the first product is a single variable, the constraint is an equation for it. Atoms come last.
equations([], _, Goals, Goals).
equations([P0|Ps], Vars, [sat(E)|Goals], Rest) :- atoms_last(P0, P1), sort(P1, P), equation(P, Vars, E), equations(Ps, Vars, Goals, Rest).
atoms_last([], []).
atoms_last([M0|Ms0], [M|Ms]) :- named(M0, M1), msort(M1, M), atoms_last(Ms0, Ms).
named([], []).
named([I|Is], [N|Ns]) :- ( I < 0 -> atom_index(N, I) ; N = I ), named(Is, Ns).
equation(P, Vars, E) :-
    (   P = [[], [I]|Ms], integer(I) -> product([I], Vars, X), sum(Ms, Vars, S), E = (X =:= S)
    ;   P = [[I]|Ms], integer(I) -> product([I], Vars, X), sum(Ms, Vars, S), E = (X =\= S)
    ;   sum(P, Vars, E)
    ).
sum([], _, 0).
sum([M|Ms], Vars, E) :- product(M, Vars, E0), sum(Ms, Vars, E0, E).
sum([], _, E, E).
sum([M|Ms], Vars, E0, E) :- product(M, Vars, E1), sum(Ms, Vars, E0#E1, E).
product([], _, 1).
product([I|Is], Vars, E) :- factor(I, Vars, E0), product(Is, Vars, E0, E).
product([], _, E, E).
product([I|Is], Vars, E0, E) :- factor(I, Vars, E1), product(Is, Vars, E0*E1, E).
factor(I, Vars, E) :- ( integer(I) -> from(Vars, I, [_-X|_]), shown_variable(X, E) ; E = I ).

% listed(+F, +Vars, +Done, +N0, -N, -Name, -Nodes, ?Rest): the nodes of a diagram, each before its successors.
listed(F, Vars, Done, N0, N, Name, Nodes, Rest) :-
    F = n(Id, I, H, L),
    (   Id =:= 0 -> Name = false, N = N0, Nodes = Rest
    ;   Id =:= 1 -> Name = true, N = N0, Nodes = Rest
    ;   entry(Done, 0, Id, 0, Name),
        (   nonvar(Name) -> N = N0, Nodes = Rest
        ;   ( I < 0 -> atom_index(X, I) ; from(Vars, I, [_-X|_]) ), Nodes = [node(N)-(v(X, I)->NameH;NameL)|Nodes1],
            listed(L, Vars, Done, N0, N1, NameL, Nodes1, Nodes2), listed(H, Vars, Done, N1, N2, NameH, Nodes2, Rest), N is N2+1, Name = node(N)
        )
    ).
% This goal can be called again, too.
'$clpb_bdd'(Nodes) :- reverse(Nodes, Reversed), defined(Reversed, [], E), posted(E).
defined([], [_-E|_], E).
defined([N-(v(X, _)->H;L)|Nodes], Known, E) :-
    ( atom(X) -> V = X ; shown_variable(X, V) ), meaning(H, Known, EH), meaning(L, Known, EL), defined(Nodes, [N-((V*EH)#(~V*EL))|Known], E).
meaning(true, _, 1).
meaning(false, _, 0).
meaning(node(N), Known, E) :- ( member(M-E0, Known), M == node(N) -> E = E0 ).

% The toplevel calls this hook. Variables that are not in the answer leave the constraints.
project_attributes(Xs, _) :- term_variables(Xs, Vs), numbered(Vs, _, Roots), projected(Roots, Vs).
projected([], _).
projected([Root|Roots], Vs) :-
    get_attr(Root, clpb, conjunction(Vars0, F0, _)), hidden(Vars0, Vs, Hidden),
    (   Hidden == [] -> true
    ;   table(Ns), without(F0, Hidden, Ns, F), remaining(Vars0, Hidden, Vars), stored(Vars, F, [Vars-F], Root), left(Hidden)
    ),
    projected(Roots, Vs).
hidden([], _, []).
hidden([I-X|Vars], Vs, Hidden) :- ( member(V, Vs), V == X -> Hidden = Hidden1 ; Hidden = [I-X|Hidden1] ), hidden(Vars, Vs, Hidden1).
left([]).
left([_-X|Vars]) :- del_attr(X, clpb), left(Vars).
