/* Constraints over the integers.
 *
 * What is known about a variable belongs to the engine, and so do the
 * relations between integers. The other constraints are propagators in this
 * file: goals of this module that wait for a change of what is known about
 * their variables. What waits is the goal itself, so that copy_term/3 shows a
 * constraint in the form in which a program can state it. */
:- module(clpfd, [ '#='/2, '#\\='/2, '#<'/2, '#>'/2, '#=<'/2, '#>='/2,
                   '#\\'/1, '#\\'/2, '#\\/'/2, '#/\\'/2, '#<==>'/2, '#==>'/2, '#<=='/2,
                   (in)/2, (ins)/2, (in_set)/2,
                   sum/3, scalar_product/4, chain/2, lex_chain/1, zcompare/3,
                   element/3, tuples_in/2, automaton/3, automaton/8,
                   all_distinct/1, all_different/1, global_cardinality/2, global_cardinality/3,
                   circuit/1, serialized/2, cumulative/1, cumulative/2, disjoint2/1,
                   indomain/1, label/1, labeling/2, transpose/2,
                   fd_var/1, fd_inf/2, fd_sup/2, fd_size/2, fd_dom/2, fd_set/2, fd_degree/2,
                   op(760, yfx, #<==>), op(750, xfy, #==>), op(750, yfx, #<==), op(740, yfx, #\/),
                   op(730, yfx, #\), op(720, yfx, #/\), op(710, fy, #\),
                   op(700, xfx, [#=, #\=, #<, #>, #=<, #>=, in, ins, in_set]), op(450, xfx, ..) ]).
:- reexport(library(fdset), [is_fdset/1, empty_fdset/1, empty_interval/2, fdset_parts/4, fdset_interval/3,
                             fdset_singleton/2, fdset_min/2, fdset_max/2, fdset_size/2, list_to_fdset/2,
                             fdset_to_list/2, range_to_fdset/2, fdset_to_range/2, fdset_add_element/3,
                             fdset_del_element/3, fdset_disjoint/2, fdset_intersect/2, fdset_intersection/3,
                             fdset_member/2, fdset_eq/2, fdset_subset/2, fdset_subtract/3, fdset_complement/2,
                             fdset_union/2, fdset_union/3, op(450, xfx, ..)]).
:- use_module(library(fdset), [set_max/2, set_size/2, set_to_list/2, set_union/2, set_union/3,
                               set_intersection/3, set_intersect/2, set_complement/2, set_subtract/3]).
:- autoload(library(error), [must_be/2, instantiation_error/1, domain_error/2, type_error/2]).
:- autoload(library(lists), [append/3, member/2, memberchk/2, nth1/3, same_length/2]).

:- create_prolog_flag(clpfd_monotonic, false, [type(boolean), keep(true)]).
% A program can ask for full propagation with this flag. Here there is only one kind.
:- create_prolog_flag(clpfd_propagation, default, [type(atom), keep(true)]).

% ---- Domains ---------------------------------------------------------

% A set of integers is a list of pairs Low-High, see library(fdset).
X in Range :- '$in'(X, Range).
X in_set Set :- ( var(Set) -> instantiation_error(Set) ; is_fdset(Set), '$tell'(X, Set) ).
Xs ins Range :- proper(Xs), '$ins'(Xs, Range).

fd_var(X) :- '$fd_known'(X).
fd_set(X, Set) :- '$fd_set'(X, Set).
fd_dom(X, Domain) :- ( integer(X) -> Domain = X..X ; '$fd_set'(X, Set), fdset_to_range(Set, Domain) ).
fd_inf(X, Low) :- '$fd_ends'(X, Low, _).
fd_sup(X, High) :- '$fd_ends'(X, _, High).
fd_size(X, Size) :- '$fd_size'(X, Size).
fd_degree(X, Degree) :- ( var(X) -> '$fd_degree'(X, Degree) ; must_be(integer, X), Degree = 0 ).

% ---- Relations -------------------------------------------------------

A #= B  :- '$constrain'(A #= B).
A #\= B :- '$constrain'(A #\= B).
A #< B  :- '$constrain'(A #< B).
A #> B  :- '$constrain'(A #> B).
A #=< B :- '$constrain'(A #=< B).
A #>= B :- '$constrain'(A #>= B).

% Calls in expanded clauses use these names directly.
clpfd_equal(A, B) :- A #= B.
clpfd_geq(A, B) :- A #>= B.
clpfd_neq(A, B) :- A #\= B.

% ---- Propagators -----------------------------------------------------

% propagation(+Goal): what Goal tells is known at once, but the relations have
% their turn when it has finished. Then the propagators run that wait for a
% variable about which more is known now. In the end the variables get the
% values that are left for them: what waits for a value outside this module
% finds every domain as narrow as it gets.
propagation(Goal) :- '$propagation'(clpfd:Goal).

% wait(+Goal, +Vars): Goal has another turn when more is known about one of
% Vars. A propagator that is not sure to have reached its fixpoint waits
% before it tells something. Its own news wakes it then like that of any other.
wait(Goal, Vars) :- open_ones(Vars, Open), ( Open == [] -> true ; '$suspend'(clpfd:Goal, Open) ).
open_ones([], []).
open_ones([X|Xs], Open) :- ( fixed(X, _) -> Open = Rest ; Open = [X|Rest] ), open_ones(Xs, Rest).
fixed(X, Value) :- ( integer(X) -> Value = X ; '$fd_ends'(X, Value, High), Value == High ).

% in_turn(+Steps): the steps of a propagator that waits already, the cheap
% ones first. As soon as one tells something new, the propagator is in the
% queue again and the next steps have time until nothing cheaper is left to do.
in_turn([]).
in_turn([Step|Steps]) :-
    '$fd_queued'(Before), call(Step), '$fd_queued'(Now), ( Before =:= Now -> in_turn(Steps) ; true ).

narrow(X, Set) :- '$tell'(X, Set).
at_least(X, Low) :- '$tell'(X, [Low-sup]).
at_most(X, High) :- '$tell'(X, [inf-High]).
except(X, Value) :- '$constrain'(X #\= Value).
same(X, Y) :- '$tell'([X, Y], [inf-sup]), '$constrain'(X #= Y).
relation(Goal) :- term_variables(Goal, Xs), '$tell'(Xs, [inf-sup]), '$constrain'(Goal).
% considered(+Terms, +Rel, +N): what follows at present if the sum is in this relation to N.
considered(Terms, Rel, N) :- sum_of(Terms, Sum), Goal =.. [Rel, Sum, N], '$consider'(Goal).
sum_of(Terms, Sum) :- ( Terms = [T|Ts] -> added(Ts, T, Sum) ; Sum = 0 ).
added([], Sum, Sum).
added([T|Ts], Sum0, Sum) :- added(Ts, Sum0+T, Sum).

propagate(lex_chain(Lists)) :- in_order(Lists).
propagate(zcompare(Order, X, Y)) :- compared(Order, X, Y).
propagate(element(N, Xs, X)) :- chosen(N, Xs, X).
propagate(global_cardinality(Xs, Pairs)) :- occurrences(Xs, Pairs, []).
propagate(global_cardinality(Xs, Pairs, Options)) :- occurrences(Xs, Pairs, Options).
propagate(circuit(Xs)) :- one_circuit(Xs).
propagate(serialized([S, T], [D, E])) :- apart(S, D, T, E).
propagate(scheduled(Tasks, Shares, Limit)) :- within_limit(Tasks, Shares, Limit).
propagate(disjoint2([R, Q])) :- disjoint_pair(R, Q).
propagate(attached(X, Prop)) :- '$later'(clpfd:attached(X, Prop)).

simple(X) :- ( var(X) -> true ; integer(X) ).
proper(Xs) :- ( is_list(Xs) -> true ; must_be(list, Xs) ).
append_term([], T, [T]).
append_term([T0|Ts], T, [T0|Us]) :- append_term(Ts, T, Us).
nonzero(X) :- fd_set(X, Set), \+ fdset:has_element(Set, 0).
values_set(Values, Set) :- sort(Values, Sorted), fdset:of_sorted(Sorted, Set).
occurs(X, [Y|Ys]) :- ( X == Y -> true ; occurs(X, Ys) ).
is_relation(_ #= _).
is_relation(_ #\= _).
is_relation(_ #< _).
is_relation(_ #> _).
is_relation(_ #=< _).
is_relation(_ #>= _).
relation_name(Rel) :- atom(Rel), Goal =.. [Rel, _, _], is_relation(Goal).

% ---- Truth values ----------------------------------------------------

% A formula is a relation like those above. What it waits for, and what is left
% of it, belongs to the engine.
#\ P       :- '$constrain'(#\ P).
P #\/ Q    :- '$constrain'(P #\/ Q).
P #/\ Q    :- '$constrain'(P #/\ Q).
P #\ Q     :- '$constrain'(P #\ Q).
P #<==> Q  :- '$constrain'(P #<==> Q).
P #==> Q   :- '$constrain'(P #==> Q).
P #<== Q   :- '$constrain'(Q #==> P).

% ---- Distinct values -------------------------------------------------

% Both take the values that some have from the others. The first one leaves only
% values that each has in some choice of different values for all.
all_distinct(Xs) :- proper(Xs), '$distinct'(Xs, all_distinct).
all_different(Xs) :- proper(Xs), '$distinct'(Xs, all_different).

% ---- Sums, chains and orders -----------------------------------------

sum(Xs, Rel, Expr) :- proper(Xs), ones(Xs, Cs), scalar_product(Cs, Xs, Rel, Expr).
ones([], []).
ones([_|Xs], [1|Cs]) :- ones(Xs, Cs).
% The sum of numbers is computed if no relation is given.
scalar_product(Cs, Xs, Rel, Expr) :-
    must_be(list(integer), Cs), must_be(list, Xs), integers(Xs),
    ( var(Rel), ground(Xs), simple(Expr) -> Rel = (#=) ; must_be(callable, Rel) ),
    ( relation_name(Rel) -> true ; domain_error(scalar_product_relation, Rel) ),
    products(Cs, Xs, Terms), sum_of(Terms, Sum), Goal =.. [Rel, Sum, Expr], '$constrain'(Goal).
products([], [], []).
products([C|Cs], [X|Xs], [C* #(X)|Ts]) :- products(Cs, Xs, Ts).

chain(Xs, Rel) :-
    proper(Xs), integers(Xs),
    ( ground(Rel) -> true ; instantiation_error(Rel) ),
    ( relation_name(Rel), Rel \== (#\=) -> true ; domain_error(chain_relation, Rel) ),
    propagation(in_relation(Xs, Rel)).
in_relation([], _).
in_relation([X|Xs], Rel) :- ( Xs = [Y|_] -> related(Rel, X, Y), in_relation(Xs, Rel) ; true ).
integers([]).
integers([X|Xs]) :- ( ( var(X) ; integer(X) ) -> true ; must_be(integer, X) ), integers(Xs).
% related(+Rel, +X, +Y): the relation between variables of a constraint.
related(Rel, X, Y) :- Goal =.. [Rel, X, Y], relation(Goal).

lex_chain(Lists) :-
    must_be(list(list), Lists), all_integers(Lists), propagation(in_order(Lists)).
all_integers([]).
all_integers([Xs|Xss]) :- integers(Xs), all_integers(Xss).
in_order([]).
in_order([Xs|Xss]) :- ( Xss = [Ys|_] -> not_after(Xs, Ys), in_order(Xss) ; true ).
% The first places at which the lists can differ decide. The numbers there
% must differ if the rest of the lists has the wrong order in any case.
not_after([], []).
not_after([X|Xs], [Y|Ys]) :-
    (   ( X == Y ; fixed(X, V), fixed(Y, W), V =:= W ) -> not_after(Xs, Ys)
    ;   \+ possibly_not_after(Xs, Ys) -> related(#<, X, Y)
    ;   fd_sup(X, High), fd_inf(Y, Low), fdset:before(High, Low) -> true
    ;   narrow([X, Y], [inf-sup]), term_variables([X, Y, Xs, Ys], Vars), wait(lex_chain([[X|Xs], [Y|Ys]]), Vars),
        fd_inf(X, L), fd_sup(Y, H), narrow(X, [inf-H]), narrow(Y, [L-sup])
    ).
possibly_not_after([], []).
possibly_not_after([X|Xs], [Y|Ys]) :-
    (   X == Y -> possibly_not_after(Xs, Ys)
    ;   fd_inf(X, L), fd_sup(Y, H), ( L == H -> possibly_not_after(Xs, Ys) ; fdset:before(L, H) )
    ).

% Order is <, = or > as X is less than, equal to or greater than Y.
zcompare(Order, X, Y) :-
    ( var(Order) -> true ; order_relation(Order, _) -> true ),
    propagation(( narrow([X, Y], [inf-sup]), compared(Order, X, Y) )).
compared(Order, X, Y) :-
    (   nonvar(Order) -> order_relation(Order, Rel), related(Rel, X, Y)
    ;   possible_orders(X, Y, [Known]) -> '$later'(Order = Known)
    ;   wait(zcompare(Order, X, Y), [Order, X, Y])
    ).
order_relation(<, #<).
order_relation(=, #=).
order_relation(>, #>).
possible_orders(X, Y, Orders) :-
    fd_set(X, A), fd_set(Y, B), A = [XL-_|_], B = [YL-_|_], set_max(A, XH), set_max(B, YH),
    findall(Order, ( X == Y -> Order = (=) ; fdset:before(XL, YH), Order = (<) ; set_intersect(A, B), Order = (=) ;
                     fdset:before(YL, XH), Order = (>) ), Orders).

% ---- Tables ----------------------------------------------------------

% The Nth element of Xs is X.
element(N, Xs, X) :-
    must_be(list, Xs), integers([N]), Xs = [_|_], length(Xs, Length),
    propagation(( narrow(N, [1-Length]), narrow(Xs, [inf-sup]), narrow(X, [inf-sup]), chosen(N, Xs, X) )).
chosen(N, Xs, X) :-
    fd_set(N, Is), fd_set(X, Set), candidates(Xs, 1, Is, Set, Js, Ys, Common),
    (   Js = [J] -> narrow(N, [J-J]), Ys = [Y], same(X, Y)
    ;   wait(element(N, Xs, X), [N, X|Ys]), fdset:of_sorted(Js, Places), narrow(N, Places),
        set_union(Common, Values), narrow(X, Values)
    ).
candidates([], _, _, _, [], [], []).
candidates([Y|Ys], I, Is, Set, Js, Zs, Common) :-
    (   fdset:has_element(Is, I), fd_set(Y, S), set_intersection(S, Set, C), C \== []
    ->  Js = [I|Js1], Zs = [Y|Zs1], Common = [C|Cs]
    ;   Js = Js1, Zs = Zs1, Common = Cs
    ),
    I1 is I+1, candidates(Ys, I1, Is, Set, Js1, Zs1, Cs).

% Every tuple is a row of the relation.
tuples_in(Tuples, Relation) :-
    must_be(list(list), Tuples), all_integers(Tuples), must_be(list(list(integer)), Relation),
    propagation(each_in_table(Tuples, Relation)).
each_in_table([], _).
each_in_table([Tuple|Tuples], Rows) :- '$table'(Tuple, Rows), each_in_table(Tuples, Rows).

% An automaton is a chain of tables. A variable between two of them is the
% state. With counters each row also has the number of its expressions.
automaton(Xs, Nodes, Arcs) :- automaton(Xs, _, Xs, Nodes, Arcs, [], [], _).
automaton(Sequence, Template, Signature, Nodes, Arcs, Counters, Initials, Finals) :-
    must_be(list(list), [Signature, Nodes, Arcs, Counters, Initials]),
    node_names(Nodes, Named, Others), arc_names(Arcs, Others), sort(Named, States), ends(Nodes, States, Sources, Sinks),
    integers(Signature), integers(Initials), updates(Arcs, Counters, [], Updates), rows(Arcs, States, Counters, Updates, Rows),
    same_length(Counters, Initials), same_length(Counters, Finals),
    propagation(( narrow(Signature, [inf-sup]), narrow(Initials, [inf-sup]), narrow(Finals, [inf-sup]),
                  narrow(Start, Sources), narrow(End, Sinks),
                  steps(Sequence, Signature, Start, End, machine(Template, Counters, Rows, Updates), Initials, Finals) )).
node_names([], Names, Names).
node_names([Node|Nodes], [N|Ns], Names) :- ( Node = source(N) -> true ; Node = sink(N) ), node_names(Nodes, Ns, Names).
arc_names([], []).
arc_names([Arc|Arcs], [From, To|Ns]) :- arc(Arc, From, _, To, _), arc_names(Arcs, Ns).
arc(arc(From, Label, To), From, Label, To, unchanged).
arc(arc(From, Label, To, Exprs), From, Label, To, Exprs).
state(N, States, I) :- nth_equal(States, N, 0, I).
nth_equal([X|Xs], Y, I0, I) :- ( X == Y -> I = I0 ; I1 is I0+1, nth_equal(Xs, Y, I1, I) ).
ends(Nodes, States, Sources, Sinks) :-
    end_states(Nodes, States, Is, Js), values_set(Is, Sources), values_set(Js, Sinks), Sources \== [], Sinks \== [].
end_states([], _, [], []).
end_states([Node|Nodes], States, Is, Js) :-
    ( Node = source(N) -> Is = [I|Is1], Js = Js1 ; Node = sink(N), Js = [I|Js1], Is = Is1 ),
    state(N, States, I), end_states(Nodes, States, Is1, Js1).
% The different updates of the counters. Without expressions they keep their values.
updates([], _, Us, Us).
updates([Arc|Arcs], Counters, Us0, Us) :-
    update(Arc, Counters, Exprs), ( nth_equal(Us0, Exprs, 1, _) -> Us1 = Us0 ; append_term(Us0, Exprs, Us1) ),
    updates(Arcs, Counters, Us1, Us).
update(Arc, Counters, Exprs) :-
    arc(Arc, _, Label, _, Exprs0), must_be(integer, Label),
    ( Exprs0 == unchanged -> Exprs = Counters ; Exprs = Exprs0, same_length(Exprs, Counters) ).
rows([], _, _, _, []).
rows([Arc|Arcs], States, Counters, Updates, [Row|Rows]) :-
    arc(Arc, From, Label, To, _), state(From, States, I), state(To, States, J),
    ( Counters == [] -> Row = [I, Label, J] ; update(Arc, Counters, Exprs), nth_equal(Updates, Exprs, 1, U), Row = [I, Label, J, U] ),
    rows(Arcs, States, Counters, Updates, Rows).
steps([], [], Start, End, _, Counters, Finals) :- same(Start, End), all_same(Counters, Finals).
steps([Item|Items], [X|Xs], Start, End, Machine, Counters, Finals) :-
    Machine = machine(_, Names, Rows, _),
    ( Items == [] -> Next = End, Later = Finals ; same_length(Counters, Later) ),
    narrow([Next|Later], [inf-sup]),
    (   Names == [] -> '$table'([Start, X, Next], Rows)
    ;   '$table'([Start, X, Next, Update], Rows), next_counters(Machine, Item, Counters, Update, Later)
    ),
    ( Items == [] -> Xs = [] ; steps(Items, Xs, Next, End, Machine, Later, Finals) ).
next_counters(machine(Template, Names, _, Updates), Item, Counters, Update, Later) :-
    updated(Updates, t(Template, Names), t(Item, Counters), 1, Update, Rows),
    Rows = [Row|_], columns(Row, Rows, Columns), chosen_each(Columns, Update, Later).
chosen_each([], _, []).
chosen_each([Column|Columns], Update, [X|Xs]) :- element(Update, Column, X), chosen_each(Columns, Update, Xs).
updated([], _, _, _, _, []).
updated([Exprs|Updates], Names, Things, I, Update, [Row|Rows]) :-
    instance(Exprs, Names, Things, Copy), evaluated(Copy, I, Update, Row),
    I1 is I+1, updated(Updates, Names, Things, I1, Update, Rows).
% Only the variables of the template and the counters stand for something else.
instance(Exprs, Names, Things, Copy) :-
    term_variables(Names, Own), term_variables(Exprs, Vars), others(Vars, Own, Rest),
    copy_term_nat(t(Names, Exprs, Rest), t(Things, Copy, Rest)).
others([], _, []).
others([X|Xs], Own, Ys) :- ( occurs(X, Own) -> Ys = Zs ; Ys = [X|Zs] ), others(Xs, Own, Zs).
% An expression that may have no value counts only if its arc is taken.
evaluated([], _, _, []).
evaluated([E|Es], I, Update, [V|Vs]) :-
    (   simple(E) -> V = E
    ;   term_variables(E, Vars), narrow([V|Vars], [inf-sup]),
        ( total(E) -> relation(V #= E) ; relation(Update #= I #==> V #= E) )
    ),
    evaluated(Es, I, Update, Vs).
total(E) :-
    (   simple(E) -> true
    ;   E =.. [Op|Es], memberchk(Op, [+, -, *, \, min, max, abs, /\, \/, xor]) -> all_total(Es)
    ;   E =.. [Op, A, B], memberchk(Op, [//, div, mod, rem]), simple(B), nonzero(B), total(A)
    ).
all_total([]).
all_total([E|Es]) :- total(E), all_total(Es).

all_same([], []).
all_same([X|Xs], [Y|Ys]) :- same(X, Y), all_same(Xs, Ys).

% ---- Occurrences -----------------------------------------------------

% Every variable has one of the keys, and each key occurs as often as its number says.
global_cardinality(Xs, Pairs) :- global_cardinality(Xs, Pairs, []).
global_cardinality(Xs, Pairs, Options) :-
    must_be(list(list), [Xs, Pairs, Options]), integers(Xs), keys_numbers(Pairs, Keys, Numbers),
    sort(Keys, Different), ( same_length(Keys, Different) -> true ; domain_error(gcc_unique_key_pairs, Pairs) ),
    length(Xs, Length), values_set(Keys, Set),
    propagation(( costs(Options, Xs, Keys), narrow(Xs, Set), narrow(Numbers, [0-Length]),
                  ( memberchk(consistency(value), Options) -> Form = [consistency(value)] ; Form = [] ),
                  occurrences(Xs, Pairs, Form) )).
keys_numbers([], [], []).
keys_numbers([Pair|Pairs], [Key|Keys], [N|Ns]) :-
    (   var(Pair) -> instantiation_error(Pair)
    ;   Pair = Key-N -> must_be(integer, Key), integers([N])
    ;   domain_error(gcc_pair, Pair)
    ),
    keys_numbers(Pairs, Keys, Ns).
% Each variable has its row of costs, one for each key.
costs(Options, Xs, Keys) :-
    (   member(cost(Cost, Matrix), Options)
    ->  must_be(list(list(integer)), Matrix), cost_rows(Xs, Matrix, Keys, Costs), related_sum(Costs, Cost)
    ;   true
    ).
cost_rows([], [], _, []).
cost_rows([X|Xs], [Row|Rows], Keys, [C|Cs]) :-
    narrow([X, C], [inf-sup]), key_costs(Keys, Row, Table), '$table'([X, C], Table), cost_rows(Xs, Rows, Keys, Cs).
key_costs(Keys, Costs, Table) :- ( Keys = [K|Ks], Costs = [C|Cs] -> Table = [[K, C]|Rest], key_costs(Ks, Cs, Rest) ; Table = [] ).
related_sum(Xs, Sum) :- sum_of(Xs, All), relation(All #= Sum).

% All steps see the same state of the variables. What they change wakes the
% constraint again.
occurrences(Xs, Pairs, Options) :-
    form(Options, Xs, Pairs, Goal), term_variables(Xs-Pairs, Vars), wait(Goal, Vars),
    known_and_open(Xs, Values, Open), counted(Pairs, Values, Open, Ns, Bounds), length(Xs, Length),
    ( Options == [] -> More = [at_most_so_often(Open, Bounds), at_least_so_often(Open, Bounds)] ; More = [] ),
    in_turn([considered(Ns, #=, Length), needed(Bounds, Open)|More]).
known_and_open([], [], []).
known_and_open([X|Xs], Values, Open) :-
    (   fixed(X, V) -> Values = [V|Vs], known_and_open(Xs, Vs, Open)
    ;   fd_set(X, Set), Open = [X-Set|Rest], known_and_open(Xs, Values, Rest)
    ).
form([], Xs, Pairs, global_cardinality(Xs, Pairs)).
form([O|Os], Xs, Pairs, global_cardinality(Xs, Pairs, [O|Os])).
% counted(+Pairs, +Values, +Open, -Numbers, -Bounds): Bounds has key(K, N, Assigned, Possible) for each key.
counted([], _, _, [], []).
counted([K-N|Pairs], Values, Open, [N|Ts], [key(K, N, Assigned, Possible)|Keys]) :-
    count_value(Values, K, 0, Assigned), count_open(Open, K, 0, Possible),
    Most is Assigned+Possible, narrow(N, [Assigned-Most]), counted(Pairs, Values, Open, Ts, Keys).
count_value([], _, N, N).
count_value([V|Vs], K, N0, N) :- ( V =:= K -> N1 is N0+1 ; N1 = N0 ), count_value(Vs, K, N1, N).
count_open([], _, N, N).
count_open([_-Set|Open], K, N0, N) :- ( fdset:has_element(Set, K) -> N1 is N0+1 ; N1 = N0 ), count_open(Open, K, N1, N).
% A key that has all its places leaves the other domains. One that needs all
% variables which can still have it gets them.
needed([], _).
needed([key(K, N, Assigned, Possible)|Keys], Open) :-
    fd_inf(N, Low), fd_sup(N, High),
    (   Possible =:= 0 -> true
    ;   High =:= Assigned -> exclude_key(Open, K)
    ;   Low =:= Assigned+Possible -> assign_key(Open, K)
    ;   true
    ),
    needed(Keys, Open).
exclude_key([], _).
exclude_key([X-Set|Open], K) :- ( fdset:has_element(Set, K) -> except(X, K) ; true ), exclude_key(Open, K).
assign_key([], _).
assign_key([X-Set|Open], K) :- ( fdset:has_element(Set, K) -> narrow(X, [K-K]) ; true ), assign_key(Open, K).
% The two halves of the constraint can be filtered one after the other. A key
% that may occur n times more is n places for a matching, a key that must
% occur n times more is n demands on the variables. A variable with a key
% that has room for all is in no tight set.
at_most_so_often(Open, Bounds) :-
    places_for(Bounds, 1, Places), tight_rows(Open, Places, Tight, Menus, Loose),
    (   Tight == [] -> true
    ;   '$distinct_domains'(Menus, Supports, Held), keep_keys(Tight, Supports, Places), full_keys(Places, Held, Loose)
    ).
places_for([], _, []).
places_for([key(K, N, Assigned, Possible)|Keys], First, [place(K, Places)|Rest]) :-
    fd_sup(N, High), Free is High-Assigned, Next is First+Free,
    ( Free >= Possible -> Places = all ; Last is Next-1, numlist_or_empty(First, Last, Places) ),
    places_for(Keys, Next, Rest).
numlist_or_empty(First, Last, Ns) :- ( First > Last -> Ns = [] ; Ns = [First|Rest], Next is First+1, numlist_or_empty(Next, Last, Rest) ).
tight_rows([], _, [], [], []).
tight_rows([X-Set|Open], Places, Tight, Menus, Loose) :-
    ( menu(Places, Set, Menu) -> Tight = [X|Xs], Menus = [Menu|Ms], Loose = Ls ; Tight = Xs, Menus = Ms, Loose = [X-Set|Ls] ),
    tight_rows(Open, Places, Xs, Ms, Ls).
menu([], _, []).
menu([place(K, Places)|Rest], Set, Menu) :-
    ( fdset:has_element(Set, K) -> Places \== all, append(Places, More, Menu) ; Menu = More ), menu(Rest, Set, More).
% The places of one key are interchangeable: the first stands for all.
keep_keys([], [], _).
keep_keys([X|Xs], [Support|Supports], Places) :-
    findall(K, ( member(place(K, [Place|_]), Places), memberchk(Place, Support) ), Ks), values_set(Ks, Set), narrow(X, Set),
    keep_keys(Xs, Supports, Places).
full_keys([], _, _).
full_keys([place(K, Places)|Rest], Held, Loose) :-
    ( is_list(Places), Places \== [], all_members(Places, Held) -> exclude_key(Loose, K) ; true ), full_keys(Rest, Held, Loose).
all_members([], _).
all_members([X|Xs], Ys) :- memberchk(X, Ys), all_members(Xs, Ys).
at_least_so_often(Open, Bounds) :-
    demands(Bounds, Open, Keys, Menus),
    ( Keys == [] -> true ; '$distinct_domains'(Menus, Supports, Held), demanded(Open, 1, Held, Keys, Supports) ).
demands([], _, [], []).
demands([key(K, N, Assigned, _)|Bounds], Open, Keys, Menus) :-
    fd_inf(N, Low), Missing is Low-Assigned,
    ( Missing > 0 -> having(Open, 1, K, Menu), repeated(Missing, K, Menu, Keys, Ks, Menus, Ms) ; Keys = Ks, Menus = Ms ),
    demands(Bounds, Open, Ks, Ms).
having([], _, _, []).
having([_-Set|Open], I, K, Is) :- ( fdset:has_element(Set, K) -> Is = [I|Js] ; Is = Js ), I1 is I+1, having(Open, I1, K, Js).
repeated(N, K, Menu, Keys, Ks, Menus, Ms) :-
    ( N =:= 0 -> Keys = Ks, Menus = Ms ; Keys = [K|Keys1], Menus = [Menu|Menus1], M is N-1, repeated(M, K, Menu, Keys1, Ks, Menus1, Ms) ).
% A variable that every way to meet the demands uses has one of the keys for which it is used.
demanded([], _, _, _, _).
demanded([X-_|Open], I, Held, Keys, Supports) :-
    (   memberchk(I, Held) -> used_for(Keys, Supports, I, Ks), values_set(Ks, Set), narrow(X, Set) ; true ),
    I1 is I+1, demanded(Open, I1, Held, Keys, Supports).
used_for([], [], _, []).
used_for([K|Keys], [Support|Supports], I, Ks) :- ( memberchk(I, Support) -> Ks = [K|Rest] ; Ks = Rest ), used_for(Keys, Supports, I, Rest).

% ---- Circuits --------------------------------------------------------

% The Kth variable is the successor of node K, and one circuit goes through all nodes.
circuit(Xs) :-
    proper(Xs), integers(Xs), length(Xs, Length),
    propagation(( narrow_nodes(Xs, 1, Length), one_circuit(Xs) )).
narrow_nodes([], _, _).
narrow_nodes([X|Xs], I, Length) :-
    narrow(X, [1-Length]), ( Length > 1 -> except(X, I) ; true ), I1 is I+1, narrow_nodes(Xs, I1, Length).
one_circuit(Xs) :-
    wait(circuit(Xs), Xs), '$distinct'(Xs, considered), length(Xs, Length), Nodes =.. [nodes|Xs],
    ( Length > 1 -> paths(Length, Length, Nodes), all_reached(Nodes, Length) ; true ).
% A path of known successors does not close before it has all nodes.
paths(0, _, _) :- !.
paths(I, Length, Nodes) :-
    path_end(I, 1, N, End, Length, Nodes), ( N < Length -> arg(End, Nodes, X), except(X, I) ; true ),
    I1 is I-1, paths(I1, Length, Nodes).
path_end(I, N0, N, End, Length, Nodes) :-
    arg(I, Nodes, X), ( fixed(X, J), N0 < Length -> N1 is N0+1, path_end(J, N1, N, End, Length, Nodes) ; N = N0, End = I ).
% Every node is reached from the first one, and reaches it.
all_reached(Nodes, Length) :-
    reached([1], Nodes, [1], Reached), length(Reached, Length), findall(I, between(1, Length, I), Is), reaching([1], Is, Nodes, [1], Length).
reached([], _, Reached, Reached).
reached([I|Is], Nodes, Seen0, Reached) :-
    arg(I, Nodes, X), fd_set(X, Set), list_to_fdset(Seen0, Seen), set_subtract(Set, Seen, New), set_to_list(New, Js),
    append(Js, Is, Todo), append(Js, Seen0, Seen1), reached(Todo, Nodes, Seen1, Reached).
reaching([], _, _, Seen, Length) :- length(Seen, Length).
reaching([J|Js], Is, Nodes, Seen, Length) :-
    findall(I, ( member(I, Is), \+ memberchk(I, Seen), arg(I, Nodes, X), fd_set(X, Set), fdset:has_element(Set, J) ), New),
    append(New, Js, Todo), append(New, Seen, Seen1), reaching(Todo, Is, Nodes, Seen1, Length).

% ---- Tasks and rectangles --------------------------------------------

% No two tasks overlap: one of them ends before the other starts.
serialized(Starts, Durations) :-
    must_be(list(integer), Durations), same_length(Starts, Durations), integers(Starts), \+ ( member(D, Durations), D < 0 ),
    propagation(( narrow(Starts, [inf-sup]), all_apart(Starts, Durations) )).
all_apart([], []).
all_apart([S|Ss], [D|Ds]) :- each_apart(Ss, Ds, S, D), all_apart(Ss, Ds).
each_apart([], [], _, _).
each_apart([T|Ts], [E|Es], S, D) :- apart(S, D, T, E), each_apart(Ts, Es, S, D).
apart(S, D, T, E) :-
    (   S == T -> ( D =:= 0 -> true ; E =:= 0 )
    ;   ( D =:= 0, E =:= 0 ) -> true
    ;   not_before(S, D, T) -> G = (T+E #=< S), relation(G)
    ;   not_before(T, E, S) -> relation(S+D #=< T)
    ;   gap(S, D, E, Gap1), gap(T, E, D, Gap2), wait(serialized([S, T], [D, E]), [S, T]), narrow(T, Gap1), narrow(S, Gap2)
    ).
% S+D is always more than T.
not_before(S, D, T) :- fd_inf(S, L), fd_sup(T, H), integer(L), integer(H), L+D > H.
% What takes E and does not overlap a task that starts at S and takes D
% starts early enough before it can start last, or when it can be over first.
gap(S, D, E, Set) :-
    fd_inf(S, Low), fd_sup(S, High),
    ( integer(Low), integer(High), A is High-E, B is Low+D, A+1 < B -> Set = [inf-A, B-sup] ; Set = [inf-sup] ).

% Tasks share a resource. At every time those that run use at most Limit of
% it. What a task uses in all is a product, for which a variable stands if
% neither its time nor its use is known.
cumulative(Tasks) :- cumulative(Tasks, [limit(1)]).
cumulative(Tasks, Options) :-
    must_be(list(list), [Tasks, Options]), resource_limit(Options, Limit),
    propagation(tasks(Tasks, Vars, Shares)), finite_all(Vars),
    ( Tasks == [] -> true ; Limit >= 0, scheduled(Tasks, Shares, Limit) ).
resource_limit(Options, Limit) :-
    (   Options == [] -> Limit = 1
    ;   Options = [limit(L)] -> must_be(integer, L), Limit = L
    ;   domain_error(cumulative_options_empty_or_limit, Options)
    ).
tasks([], [], []).
tasks([Task|Tasks], [S, E|Vars], [Share|Shares]) :-
    ( var(Task) -> instantiation_error(Task) ; Task = task(S, D, E, C, _) ),
    narrow([S, E], [inf-sup]), narrow(D, [1-sup]), narrow(C, [0-sup]),
    relation(S+D #= E),
    ( ( fixed(D, _) ; fixed(C, _) ) -> Share = none ; relation(D*C #= Share) ), tasks(Tasks, Vars, Shares).
% What waits can also be called when the domains are not known yet.
scheduled(Tasks, Shares, Limit) :-
    propagation(within_limit(Tasks, Shares, Limit)).
within_limit(Tasks, Shares, Limit) :-
    task_variables(Tasks, Numbers), term_variables(Numbers-Shares, Vars), wait(scheduled(Tasks, Shares, Limit), Vars),
    bounded_tasks(Tasks, Shares, Limit, Bounds, Parts, []), starts(Bounds, Pairs0), keysort(Pairs0, Pairs), started(Pairs, Limit),
    keysort(Parts, Events), segments(Events, 0, Limit, Segments),
    open_tasks(Bounds, Open),
    (   Open == [] -> true
    ;   in_turn([beside_segments(Open, Segments, Limit), together(Segments, Bounds, Limit), beside_tasks(Open, Bounds, Limit), enough_time(Bounds, Limit)])
    ).
task_variables([], []).
task_variables([task(S, D, E, C, _)|Tasks], [n(S, D, E, C)|Ns]) :- task_variables(Tasks, Ns).
% t(S, E, C, First, Last, Over, End, Least, R, Share): the task starts from
% First to Last, is over from Over to End, takes at least the time Least and
% uses at least R. From Last to Over it runs in any case. Share is a term.
bounded_tasks([], [], _, [], Parts, Parts).
bounded_tasks([task(S, D, E, C, _)|Tasks], [Share|Shares], Limit, Bounds, Parts, Rest) :-
    at_most(C, Limit), fd_inf(S, First), fd_sup(S, Last), fd_inf(E, Over), fd_sup(E, End), fd_inf(D, Least), fd_inf(C, R),
    (   all_known([First, Last, Over, End, Least, R])
    ->  ( Share \== none -> Term = 1*Share ; fixed(D, V) -> Term = V*C ; fixed(C, V), Term = V*D ),
        Bounds = [t(S, E, C, First, Last, Over, End, Least, R, Term)|Others],
        ( Last < Over -> M is -R, Parts = [Last-R, Over-M|More] ; Parts = More )
    ;   Bounds = Others, Parts = More
    ),
    bounded_tasks(Tasks, Shares, Limit, Others, More, Rest).
% Tasks with the same start need their parts of the resource at the same time.
starts([], []).
starts([t(S, _, _, _, _, _, _, _, R, _)|Tasks], [S-R|Pairs]) :- starts(Tasks, Pairs).
started([], _).
started([S-R|Pairs], Limit) :-
    R =< Limit, ( Pairs = [T-Q|Pairs1], S == T -> Sum is R+Q, started([S-Sum|Pairs1], Limit) ; started(Pairs, Limit) ).
all_known([]).
all_known([X|Xs]) :- integer(X), all_known(Xs).
open_tasks([], []).
open_tasks([Task|Tasks], Open) :-
    Task = t(S, E, C, _, _, _, _, _, _, _), ( fixed(S, _), fixed(E, _), fixed(C, _) -> Open = Rest ; Open = [Task|Rest] ), open_tasks(Tasks, Rest).
segments([], _, _, []).
segments([A-R|Events], Used0, Limit, Segments) :-
    Used is Used0+R,
    ( Events = [B-_|_], A < B -> Used =< Limit, Segments = [segment(A, B, Used)|Rest] ; Segments = Rest ), segments(Events, Used, Limit, Rest).

% A task that does not fit beside those that run in any case runs before or after them.
beside_segments([], _, _).
beside_segments([Task|Tasks], Segments, Limit) :- beside_each(Segments, Task, Limit), beside_segments(Tasks, Segments, Limit).
beside_each([], _, _).
beside_each([segment(A, B, Used)|Segments], Task, Limit) :-
    Task = t(S, E, _, _, Last, Over, _, Least, R, _),
    ( Used+R =< Limit -> true ; Last =< A, B =< Over -> true ; outside(S, E, Least, A, B) ), beside_each(Segments, Task, Limit).
outside(S, E, Least, A, B) :-
    fd_sup(S, Last), fd_inf(E, Over),
    (   Last < B -> at_most(E, A)
    ;   Over > A -> at_least(S, B)
    ;   S1 is A-Least, S1+1 < B -> E1 is B+Least, narrow(S, [inf-S1, B-sup]), narrow(E, [inf-A, E1-sup])
    ;   true
    ).
% Those that run in any case leave each other their part of the resource.
together([], _, _).
together([segment(A, B, _)|Segments], Tasks, Limit) :-
    running(Tasks, A, B, Terms), term_variables(Terms, Vars),
    ( Vars == [] -> true ; considered(Terms, #=<, Limit) ), together(Segments, Tasks, Limit).
running([], _, _, []).
running([t(_, _, C, _, Last, Over, _, _, _, _)|Tasks], A, B, Terms) :-
    ( Last =< A, B =< Over -> Terms = [1*C|Ts] ; Terms = Ts ), running(Tasks, A, B, Ts).
% Two tasks that need more than there is are not at work at the same time.
beside_tasks([], _, _).
beside_tasks([Task|Tasks], All, Limit) :- beside_others(All, Task, Limit), beside_tasks(Tasks, All, Limit).
beside_others([], _, _).
beside_others([Other|Others], Task, Limit) :-
    Task = t(S, E, _, _, _, _, _, Least, R, _), Other = t(T, _, _, _, Last, Over, _, _, Q, _),
    ( S \== T, R+Q > Limit -> outside(S, E, Least, Last, Over) ; true ), beside_others(Others, Task, Limit).
% What cannot start before A nor end after B takes its share between the two.
% All tasks together tell how early the first of them starts and how late
% the last one ends.
enough_time(Tasks, Limit) :-
    windows(Tasks, Windows, Terms), sort(1, @>=, Windows, Sorted), each_end(Sorted, Sorted, Limit),
    all_together(Windows, Start, End, 0, Energy), ( Energy =:= 0 -> Length = 0 ; Length is -(-Energy div Limit) ),
    Latest is End-Length, Earliest is Start+Length, one_of(Tasks, first(Latest)), one_of(Tasks, last(Earliest)),
    All is Limit*(End-Start), term_variables(Terms, Vars), ( Vars == [] -> true ; considered(Terms, #=<, All) ).
windows([], [], []).
windows([t(_, _, _, First, _, _, End, Least, R, Term)|Tasks], [window(First, End, Energy)|Windows], [Term|Terms]) :-
    ( Term = 1*Share, var(Share), fd_inf(Share, Low), integer(Low), Low > Least*R -> Energy = Low ; Energy is Least*R ),
    windows(Tasks, Windows, Terms).
each_end([], _, _).
each_end([window(_, B, _)|Rest], Windows, Limit) :- within(Windows, B, 0, Limit), each_end(Rest, Windows, Limit).
within([], _, _, _).
within([window(A, End, Energy)|Windows], B, Used0, Limit) :-
    ( End =< B -> Used is Used0+Energy, Used =< Limit*(B-A) ; Used = Used0 ), within(Windows, B, Used, Limit).
all_together([window(A, B, Energy)|Windows], Start, End, Sum0, Sum) :-
    Sum1 is Sum0+Energy,
    (   Windows == [] -> Start = A, End = B, Sum = Sum1
    ;   all_together(Windows, Start0, End0, Sum1, Sum), Start is min(A, Start0), End is max(B, End0)
    ).
% If only one task can be the one that starts or ends in time, it is.
one_of(Tasks, Role) :-
    candidate_tasks(Tasks, Role, Candidates), Candidates = [Task|Others], ( Others == [] -> in_role(Role, Task) ; true ).
candidate_tasks([], _, []).
candidate_tasks([Task|Tasks], Role, Candidates) :-
    ( can_be(Role, Task) -> Candidates = [Task|Rest] ; Candidates = Rest ), candidate_tasks(Tasks, Role, Rest).
can_be(first(Latest), t(_, _, _, First, _, _, _, _, _, _)) :- First =< Latest.
can_be(last(Earliest), t(_, _, _, _, _, _, End, _, _, _)) :- End >= Earliest.
in_role(first(Latest), t(S, _, _, _, _, _, _, _, _, _)) :- at_most(S, Latest).
in_role(last(Earliest), t(_, E, _, _, _, _, _, _, _, _)) :- at_least(E, Earliest).

% Rectangles F(X, W, Y, H) do not overlap: if they overlap in one direction
% they are apart in the other one. A size of 0 counts as a point, which
% overlaps a range that it is in. If all sizes are positive this says that
% the rectangles are apart in one of the directions.
disjoint2(Rectangles) :-
    must_be(list, Rectangles), no_unknown(Rectangles), propagation(all_disjoint(Rectangles)).
no_unknown([]).
no_unknown([X|Xs]) :- ( var(X) -> instantiation_error(X) ; true ), no_unknown(Xs).
all_disjoint([]).
all_disjoint([R|Rs]) :- each_disjoint(Rs, R), all_disjoint(Rs).
each_disjoint([], _).
each_disjoint([Q|Qs], R) :- disjoint_pair(R, Q), each_disjoint(Qs, R).
disjoint_pair(R, Q) :-
    R =.. [_, X, W, Y, H], Q =.. [_, X1, W1, Y1, H1], narrow([X, W, Y, H, X1, W1, Y1, H1], [inf-sup]),
    (   positive([W, H, W1, H1])
    ->  apart_ways([X+W #=< X1, X1+W1 #=< X, Y+H #=< Y1, Y1+H1 #=< Y], 1, Ways),
        (   Ways == entailed -> true
        ;   Ways = [_-Way] -> relation(Way)
        ;   term_variables(R-Q, Vars), wait(disjoint2([R, Q]), Vars),
            ( Ways = [1-_, 2-_] -> apart_ranges(X, W, X1, W1) ; Ways = [3-_, 4-_] -> apart_ranges(Y, H, Y1, H1) ; Ways = [_|_] )
        )
    ;   overlap_implies_apart(X, W, X1, W1, Y, H, Y1, H1), overlap_implies_apart(Y, H, Y1, H1, X, W, X1, W1)
    ).
positive([]).
positive([X|Xs]) :- fd_inf(X, Low), integer(Low), Low > 0, positive(Xs).
% The relations of which one must hold, without those that cannot.
apart_ways([], _, []).
apart_ways([Way|Ways], I, Possible) :-
    '$fd_verdict'(Way, T, _), I1 is I+1,
    ( T == 1 -> Possible = entailed ; apart_ways(Ways, I1, Rest), ( Rest == entailed -> Possible = entailed ; T == 0 -> Possible = Rest ; Possible = [I-Way|Rest] ) ).
apart_ranges(X, W, Y, V) :- fd_inf(W, D), fd_inf(V, E), gap(X, D, E, Gap1), gap(Y, E, D, Gap2), narrow(Y, Gap1), narrow(X, Gap2).
overlap_implies_apart(X, W, X1, W1, Y, H, Y1, H1) :-
    Apart = (Y+H #=< Y1 #\/ Y1+H1 #=< Y),
    relation(X #=< X1 #/\ X1 #< X+W #==> Apart), relation(X1 #=< X #/\ X #< X1+W1 #==> Apart).

% ---- Constraints of a program ----------------------------------------

% The interface that the manual describes. run_propagator(+Constraint, +State)
% says what the constraint does whenever a variable that it is attached to
% changes. It runs like any other goal, when all domains are up to date.
:- multifile run_propagator/2.
:- dynamic run_propagator/2.
make_propagator(Constraint, propagator(Constraint, state(_, _))).
init_propagator(X, Prop) :-
    (   integer(X) -> true
    ;   propagation(narrow(X, [inf-sup])), Prop = propagator(_, state(_, Attached)), added(X, Attached), attach(X, Prop)
    ).
added(X, Attached) :- ( var(Attached) -> Attached = [X|_] ; Attached = [_|Rest], added(X, Rest) ).
attach(X, Prop) :- ( var(X) -> '$suspend'(clpfd:attached(X, Prop), [X]) ; true ).
attached(X, Prop) :-
    ( Prop = propagator(_, state(Dead, _)), Dead == dead -> true ; attach(X, Prop), trigger_once(Prop) ).
trigger_once(propagator(Constraint, State)) :- ( State = state(Dead, _), Dead == dead -> true ; run_propagator(Constraint, State) ).
% Nothing is left of a dead propagator: what waits wakes for the last time.
kill(state(dead, Attached)) :- released(Attached).
released(Attached) :- ( var(Attached) -> true ; Attached = [X|Rest], ( var(X) -> '$notify'(X, clpfd) ; true ), released(Rest) ).

% ---- Enumeration -----------------------------------------------------

indomain(X) :- label([X]).
label(Xs) :- labeling([], Xs).
labeling(Options, Xs) :-
    proper(Options), proper(Xs), finite_all(Xs),
    choices(Options, Options, Select, Order, How, Objectives),
    ( Select = leftmost -> true ; true ), ( Order = up -> true ; true ), ( How = step -> true ; true ),
    search(Objectives, by(Select, Order, How), Xs).
finite_all([]).
finite_all([X|Xs]) :- fd_size(X, Size), ( integer(Size) -> true ; instantiation_error(X) ), finite_all(Xs).
choices([], _, _, _, _, []).
choices([Option|Rest], All, Select, Order, How, Objectives) :-
    (   var(Option) -> instantiation_error(Option)
    ;   ( Option = min(_) ; Option = max(_) ) -> Objectives = [Option|More]
    ;   choice(Option, Select, Order, How, Field) -> Objectives = More
    ;   domain_error(labeling_option, Option)
    ),
    (   var(Field) -> Field = Option
    ;   Field == Option -> domain_error(nonrepeating_labeling_options, All)
    ;   domain_error(consistent_labeling_options, All)
    ),
    choices(Rest, All, Select, Order, How, More).
choice(leftmost, Select, _, _, Select).
choice(ff, Select, _, _, Select).
choice(ffc, Select, _, _, Select).
choice(min, Select, _, _, Select).
choice(max, Select, _, _, Select).
choice(up, _, Order, _, Order).
choice(down, _, Order, _, Order).
choice(step, _, _, How, How).
choice(enum, _, _, How, How).
choice(bisect, _, _, How, How).

% The solutions come in the order of the first objective, those with the
% same value in the order of the next one, and in the end as the variables
% are assigned.
search([], By, Xs) :- assign(Xs, By).
search([Objective|More], By, Xs) :- Objective =.. [End, Expr], V #= Expr, best_first(End, V, More, By, Xs).
best_first(End, V, More, By, Xs) :-
    findall(V, once(assigned(Xs, By, V)), [Value]), improved(End, V, By, Xs, Value, Best),
    ( V = Best, search(More, By, Xs) ; beyond(End, Best, V), best_first(End, V, More, By, Xs) ).
improved(End, V, By, Xs, Value0, Value) :-
    (   findall(V, once(( beyond(End, V, Value0), assigned(Xs, By, V) )), [Value1])
    ->  improved(End, V, By, Xs, Value1, Value)
    ;   Value = Value0
    ).
beyond(min, V, Value) :- V #< Value.
beyond(max, V, Value) :- V #> Value.
assigned(Xs, By, V) :- assign(Xs, By), ( integer(V) -> true ; instantiation_error(V) ).

% A value is given like any other domain, so that all constraints on the
% variable meet it at once. After a choice between two halves the next
% variable is selected anew.
assign(Xs, By) :-
    By = by(Select, Order, How),
    (   '$fd_select'(Select, Xs, X, Rest)
    ->  (   How == enum -> fd_set(X, Set), value_in(Order, Set, Value), narrow(X, [Value-Value]), assign(Rest, By)
        ;   How == step
        ->  ( Order == up -> fd_inf(X, Value) ; fd_sup(X, Value) ),
            ( narrow(X, [Value-Value]), assign(Rest, By) ; except(X, Value), assign(Xs, By) )
        ;   fd_inf(X, Low), fd_sup(X, High), Mid is (Low+High) div 2, half(Order, X, Mid), assign(Xs, By)
        )
    ;   true
    ).
value_in(up, Set, X) :- fdset:element_of(Set, X).
value_in(down, Set, X) :- fdset:descending(Set, X).
half(up, X, Mid) :- ( X #=< Mid ; X #> Mid ).
half(down, X, Mid) :- ( X #> Mid ; X #=< Mid ).

% ---- Matrices --------------------------------------------------------

% Rows must be proper and rectangular. Taking the heads together
% preserves identity of the cells, including attributed variables.
transpose(Rows, Columns) :-
    must_be(list(list), Rows),
    ( Rows = [] -> Columns = [] ; Rows = [Row|_], columns(Row, Rows, Columns) ).
columns([], Rows, []) :- empty_rows(Rows).
columns([_|Xs], Rows, [Column|Rest]) :- column(Rows, Column, Tails), columns(Xs, Tails, Rest).
empty_rows([]).
empty_rows([[]|Rows]) :- empty_rows(Rows).
column([], [], []).
column([[X|Xs]|Rows], [X|Column], [Xs|Tails]) :- column(Rows, Column, Tails).

% ---- Rewriting -------------------------------------------------------

% If all variables of a constraint are integers when it is called, plain
% arithmetic does the same. So N1 #= N-1 in a clause becomes
%     ( integer(N), ( var(N1) -> true ; integer(N1) ) -> N1 is N-1 ; clpfd:general(N1 #= N-1) )
% and N1 is not tested if this is the first goal that mentions it.
:- create_prolog_flag(optimise_clpfd, true, [type(boolean), keep(true)]).
general(Constraint) :- call(Constraint).

rewritten(Constraint, Goal) :-
    nonvar(Constraint), calculation(Constraint, Vars, Tests, Calculation), \+ ( member(V, Vars), var_property(V, fresh(true)) ),
    current_prolog_flag(optimise_clpfd, true), \+ current_prolog_flag(clpfd_monotonic, true),
    prolog_load_context(module, M), predicate_property(M:Constraint, imported_from(clpfd)),
    integer_tests(Vars, Tests, All), ( All == [] -> Goal = Calculation ; conjunction(All, Test), Goal = ( Test -> Calculation ; clpfd:general(Constraint) ) ).
% calculation(+Constraint, -Vars, -Tests, -Goal): Goal is the same if Vars are integers and the Tests hold.
calculation(X #= Y, Vars, Tests, Goal) :-
    (   var(X), computable(Y, [], Vars, Tests, Tests1), \+ occurs(X, Vars) -> Goal = ( X is Y ), result_test(X, Tests1)
    ;   var(Y), computable(X, [], Vars, Tests, Tests1), \+ occurs(Y, Vars) -> Goal = ( Y is X ), result_test(Y, Tests1)
    ;   both_computable(X, Y, Vars, Tests), Goal = ( X =:= Y )
    ).
calculation(X #\= Y, Vars, Tests, X =\= Y) :- both_computable(X, Y, Vars, Tests).
calculation(X #< Y, Vars, Tests, X < Y) :- both_computable(X, Y, Vars, Tests).
calculation(X #> Y, Vars, Tests, X > Y) :- both_computable(X, Y, Vars, Tests).
calculation(X #=< Y, Vars, Tests, X =< Y) :- both_computable(X, Y, Vars, Tests).
calculation(X #>= Y, Vars, Tests, X >= Y) :- both_computable(X, Y, Vars, Tests).
calculation(X in Range, [X], [], ( X >= Low, X =< High )) :- var(X), nonvar(Range), Range = Low..High, integer(Low), integer(High).
result_test(X, Tests) :- ( var_property(X, fresh(true)) -> Tests = [] ; Tests = [( var(X) -> true ; integer(X) )] ).
both_computable(X, Y, Vars, Tests) :- computable(X, [], Vars1, Tests, Tests1), computable(Y, Vars1, Vars, Tests1, []).
% computable(+Expression, +Vars0, -Vars, -Tests, ?Rest): is/2 gives the value of the expression.
computable(E, Vars0, Vars, Tests, Rest) :-
    (   var(E) -> Tests = Rest, ( occurs(E, Vars0) -> Vars = Vars0 ; Vars = [E|Vars0] )
    ;   integer(E) -> Tests = Rest, Vars = Vars0
    ;   total(E, Es) -> all_computable(Es, Vars0, Vars, Tests, Rest)
    ;   partial(E, A, B, Relation, Limit), computable(A, Vars0, Vars1, Tests, Tests1), computable(B, Vars1, Vars, Tests1, Tests2),
        Test =.. [Relation, B, Limit], ( integer(B) -> call(Test), Tests2 = Rest ; Tests2 = [Test|Rest] )
    ).
all_computable([], Vars, Vars, Rest, Rest).
all_computable([E|Es], Vars0, Vars, Tests, Rest) :- computable(E, Vars0, Vars1, Tests, Tests1), all_computable(Es, Vars1, Vars, Tests1, Rest).
total(-A, [A]).
total(abs(A), [A]).
total(\A, [A]).
total(A+B, [A, B]).
total(A-B, [A, B]).
total(A*B, [A, B]).
total(min(A, B), [A, B]).
total(max(A, B), [A, B]).
total(A/\B, [A, B]).
total(A\/B, [A, B]).
total(A xor B, [A, B]).
% These have a value only if the second argument is right.
partial(A//B, A, B, =\=, 0).
partial(A div B, A, B, =\=, 0).
partial(A mod B, A, B, =\=, 0).
partial(A rem B, A, B, =\=, 0).
partial(A^B, A, B, >=, 0).
integer_tests([], Tests, Tests).
integer_tests([V|Vars], Tests0, Tests) :- integer_tests(Vars, [integer(V)|Tests0], Tests).
conjunction([G|Gs], Goal) :- ( Gs == [] -> Goal = G ; Goal = ( G, Rest ), conjunction(Gs, Rest) ).

% The goals of this file itself come before this hook.
:- multifile system:goal_expansion/2.
:- dynamic system:goal_expansion/2.
system:goal_expansion(Constraint, Goal) :- clpfd:rewritten(Constraint, Goal).
