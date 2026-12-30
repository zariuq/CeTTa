/* Constraints over the integers.
 *
 * A constraint is a goal of this module. It narrows the domains of its
 * variables, and while it may narrow them again it waits for a change of
 * one of them. What waits is the goal itself, so that copy_term/3 shows a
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
:- use_module(library(fdset), [set_max/2, set_size/2, set_to_list/2, set_without/3, set_union/2, set_union/3,
                               set_intersection/3, set_intersect/2, set_complement/2, set_subtract/3]).
:- autoload(library(error), [must_be/2, instantiation_error/1, domain_error/2, type_error/2]).
:- autoload(library(assoc), [get_assoc/3, put_assoc/4]).
:- autoload(library(lists), [append/3, member/2, memberchk/2, nth1/3, same_length/2]).

:- create_prolog_flag(clpfd_monotonic, false, [type(boolean), keep(true)]).
% A program can ask for full propagation with this flag. Here there is only one kind.
:- create_prolog_flag(clpfd_propagation, default, [type(atom), keep(true)]).

% ---- Domains ---------------------------------------------------------

% The attribute of a variable is the set of its values, see library(fdset).
X in Range :- integers([X]), range_to_fdset(Range, Set), propagation(narrow(X, Set)).
X in_set Set :- ( var(Set) -> instantiation_error(Set) ; is_fdset(Set), propagation(narrow(X, Set)) ).
Xs ins Range :- must_be(list, Xs), integers(Xs), range_to_fdset(Range, Set), propagation(narrow_all(Xs, Set)).

attr_unify_hook(Set, X) :- ( integer(X) -> fdset:has_element(Set, X) ; propagation(narrow(X, Set)) ).
% Any constraint that waits for a variable says that it is an integer.
attribute_goals(X) -->
    { fd_dom(X, Domain) },
    ( { Domain == inf..sup, '$waiting'(X, Goals), constrained(Goals, X) } -> [] ; [clpfd:(X in Domain)] ).
constrained([Goal|Goals], X) :-
    ( Goal = clpfd:Constraint, term_variables(Constraint, Xs), occurs(X, Xs) -> true ; constrained(Goals, X) ).
occurs(X, [Y|Ys]) :- ( X == Y -> true ; occurs(X, Ys) ).

fd_var(X) :- var(X), get_attr(X, clpfd, _).
fd_set(X, Set) :-
    (   var(X) -> ( get_attr(X, clpfd, Known) -> Set = Known ; Set = [inf-sup] )
    ;   integer(X) -> Set = [X-X]
    ;   type_error(integer, X)
    ).
fd_dom(X, Domain) :- ( integer(X) -> Domain = X..X ; fd_set(X, Set), fdset_to_range(Set, Domain) ).
fd_inf(X, Low) :- fd_set(X, [Low-_|_]).
fd_sup(X, High) :- fd_set(X, Set), set_max(Set, High).
fd_size(X, Size) :- fd_set(X, Set), set_size(Set, Size).
% The number of constraints that wait for X. For all_distinct/1 it is two,
% as it does what all_different/1 does and more.
fd_degree(X, Degree) :-
    ( var(X) -> '$waiting'(X, Goals), degree(Goals, X, 0, Degree) ; must_be(integer, X), Degree = 0 ).
degree([], _, Degree, Degree).
degree([Goal|Goals], X, Degree0, Degree) :-
    (   Goal = clpfd:Constraint, term_variables(Constraint, Xs), occurs(X, Xs)
    ->  ( Constraint = all_distinct(_) -> Degree1 is Degree0+2 ; Degree1 is Degree0+1 )
    ;   Degree1 = Degree0
    ),
    degree(Goals, X, Degree1, Degree).

% ---- Propagation -----------------------------------------------------

% A narrower domain wakes the constraints that wait for it. They form a
% queue, so that each of them meets all changes so far at once. Variables
% with one value left are bound when the queue is empty: what waits for a
% binding outside this module then finds every domain as narrow as it gets.
propagation(Goal) :-
    (   propagating -> call(Goal)
    ;   b_setval(clpfd_queue, Queue), b_setval(clpfd_after, After), b_setval(clpfd_moves, 0-t),
        call(Goal), work_off(Queue),
        b_setval(clpfd_queue, idle), run_all(After)
    ).
propagating :- nb_current(clpfd_queue, Now), var(Now).
work_off(Queue) :- ( var(Queue) -> true ; Queue = [Goal|Rest], propagate(Goal), work_off(Rest) ).
run_all(Goals) :- ( var(Goals) -> true ; Goals = [Goal|Rest], ( Goal = (X = Y) -> X = Y ; call(Goal) ), run_all(Rest) ).

% queued(+Goal): during a propagation Goal takes its place in the queue.
queued(Goal) :- nb_current(clpfd_queue, [Goal|Rest]), b_setval(clpfd_queue, Rest).
% after(+Goal): Goal runs when the queue is empty.
after(Goal) :- b_getval(clpfd_after, [Goal|Rest]), b_setval(clpfd_after, Rest).

% wait(+Goal, +Vars): until one of Vars changes. A propagator that is not
% sure to have reached its fixpoint waits before it narrows a domain. Its
% own changes wake it then like those of any other.
wait(Goal, Vars) :- open_ones(Vars, Open), ( Open == [] -> true ; '$suspend'(clpfd:Goal, Open) ).
open_ones([], []).
open_ones([X|Xs], Open) :- ( fixed(X, _) -> Open = Rest ; Open = [X|Rest] ), open_ones(Xs, Rest).
fixed(X, Value) :- ( integer(X) -> Value = X ; get_attr(X, clpfd, [Value-High]), Value == High ).

% in_turn(+Steps): the steps of a propagator that waits already, the cheap
% ones first. As soon as one changes a domain, the propagator is in the queue
% again and the next steps have time until nothing cheaper is left to do.
in_turn([]).
in_turn([Step|Steps]) :-
    nb_current(clpfd_queue, Before), call(Step), nb_current(clpfd_queue, Now), ( Before == Now -> in_turn(Steps) ; true ).

narrow_all([], _).
narrow_all([X|Xs], Set) :- narrow(X, Set), narrow_all(Xs, Set).
narrow(X, Set) :-
    (   nonvar(X) -> must_be(integer, X), fdset:has_element(Set, X)
    ;   get_attr(X, clpfd, Old)
    ->  set_intersection(Old, Set, New), ( Old == New -> true ; change(X, New) )
    ;   Set == [inf-sup] -> put_attr(X, clpfd, Set)
    ;   change(X, Set)
    ).
change(X, Set) :-
    Set = [Low-High|More], put_attr(X, clpfd, Set),
    (   Low == High, More == [] -> after(X = Low), progress(X)
    ;   integer(Low), ( More == [] -> integer(High) ; set_max(More, Max), integer(Max) ) -> progress(X)
    ;   moves(X, Tells), ( Tells == yes -> '$notify'(X, clpfd) ; true )
    ).
% Finite domains can change only finitely often.
progress(X) :- b_setval(clpfd_moves, 0-t), '$notify'(X, clpfd).
% Infinite ones could go on forever, as with X #> Y, Y #> X, X #> 0. If one
% of them has changed more often than there are variables that have changed
% at all, some constraints chase each other in a circle. The new domain
% stays, but it wakes nothing.
moves(X, Tells) :-
    b_getval(clpfd_moves, Count0-Moves0),
    ( get_assoc(X, Moves0, N0) -> Count = Count0, N is N0+1 ; Count is Count0+1, N = 1 ),
    put_assoc(X, Moves0, N, Moves), b_setval(clpfd_moves, Count-Moves), ( N =< Count -> Tells = yes ; Tells = no ).
% Cutting off an end is the most frequent change. It needs no intersection
% if the domain has no gaps.
at_least(X, Low) :-
    (   get_attr(X, clpfd, [L-H|More])
    ->  (   integer(L), L >= Low -> true
        ;   More == [] -> ( H == sup -> true ; Low =< H ), change(X, [Low-H])
        ;   narrow(X, [Low-sup])
        )
    ;   narrow(X, [Low-sup])
    ).
at_most(X, High) :-
    (   get_attr(X, clpfd, [L-H|More])
    ->  (   More \== [] -> narrow(X, [inf-High])
        ;   integer(H), H =< High -> true
        ;   ( L == inf -> true ; L =< High ), change(X, [L-High])
        )
    ;   narrow(X, [inf-High])
    ).
except(X, Value) :- set_complement([Value-Value], Set), narrow(X, Set).

% ---- Arithmetic relations --------------------------------------------

A #= B  :- relation(A #= B).
A #\= B :- relation(A #\= B).
A #< B  :- relation(A #< B).
A #> B  :- relation(A #> B).
A #=< B :- relation(A #=< B).
A #>= B :- relation(A #>= B).

% Calls in expanded clauses use these names directly.
clpfd_equal(A, B) :- A #= B.
clpfd_geq(A, B) :- A #>= B.
clpfd_neq(A, B) :- A #\= B.

% The reducer of the engine reads linear relations. It decides what it can
% and leaves the rest to bound/1 and linear/3.
relation(Goal) :-
    (   queued(Goal) -> true
    ;   arg(1, Goal, A), arg(2, Goal, B), reducible(A, 400), reducible(B, 400) -> '$clpfd'(Goal)
    ;   ( Goal = (A #< B) -> Read = (B #> A) ; Goal = (A #=< B) -> Read = (B #>= A) ; Read = Goal ),
        propagation(read_relation(Read))
    ).
reducible(E, Depth) :-
    (   var(E) -> \+ current_prolog_flag(clpfd_monotonic, true)
    ;   integer(E) -> true
    ;   Depth > 0, D is Depth-1, reducible_sum(E, D)
    ).
reducible_sum(A+B, D) :- reducible(A, D), reducible(B, D).
reducible_sum(A-B, D) :- reducible(A, D), reducible(B, D).
reducible_sum(-A, D) :- reducible(A, D).
reducible_sum(A*B, D) :- ( integer(A) -> reducible(B, D) ; integer(B), reducible(A, D) ).

% Relations that wait are linear with their first variable on the left, or
% have an operation there.
propagate(A #= B) :- woken_relation(A #= B, A).
propagate(A #\= B) :- woken_relation(A #\= B, A).
propagate(A #< B) :- woken_relation(A #< B, A).
propagate(A #> B) :- woken_relation(A #> B, A).
propagate(A #=< B) :- woken_relation(A #=< B, A).
propagate(A #>= B) :- woken_relation(A #>= B, A).
propagate(#\ P) :- holds(#\ P).
propagate(P #\/ Q) :- holds(P #\/ Q).
propagate(P #/\ Q) :- holds(P #/\ Q).
propagate(P #\ Q) :- holds(P #\ Q).
propagate(P #<==> Q) :- holds(P #<==> Q).
propagate(P #==> Q) :- holds(P #==> Q).
propagate(P #<== Q) :- holds(P #<== Q).
propagate(all_distinct(Xs)) :- distinct(Xs, all_distinct(Xs)).
propagate(all_different(Xs)) :- distinct(Xs, all_different(Xs)).
propagate(scalar_product(Cs, Xs, Rel, Expr)) :- product_relation(Cs, Xs, Rel, Expr).
propagate(lex_chain(Lists)) :- in_order(Lists).
propagate(zcompare(Order, X, Y)) :- compared(Order, X, Y).
propagate(element(N, Xs, X)) :- chosen(N, Xs, X).
propagate(tuples_in([Tuple], Rows)) :- row(Tuple, Rows, woken).
propagate(global_cardinality(Xs, Pairs)) :- occurrences(Xs, Pairs, []).
propagate(global_cardinality(Xs, Pairs, Options)) :- occurrences(Xs, Pairs, Options).
propagate(circuit(Xs)) :- one_circuit(Xs).
propagate(serialized([S, T], [D, E])) :- apart(S, D, T, E).
propagate(scheduled(Tasks, Shares, Limit)) :- within_limit(Tasks, Shares, Limit).
propagate(disjoint2([R, Q])) :- disjoint_pair(R, Q).
propagate(attached(X, Prop)) :- after(attached(X, Prop)).
woken_relation(Goal, A) :-
    (   \+ current_prolog_flag(clpfd_monotonic, true), linear_side(A) -> '$clpfd'(Goal)
    ;   read_relation(Goal)
    ).
linear_side(A) :- ( simple(A) -> true ; A = _+_ -> true ; A = C*_, integer(C) ).
simple(X) :- ( var(X) -> true ; integer(X) ).

% What the reducer returns: the variables are integers,
integer_arguments(Goal) :- term_variables(Goal, Vars), propagation(narrow_all(Vars, [inf-sup])).
% a variable has a bound,
bound(Goal) :- propagation(simple_relation(Goal)).
simple_relation(X #= Y) :- same(X, Y).
simple_relation(X #\= N) :- ( integer(N) -> except(X, N) ; except(N, X) ).
simple_relation(X #=< N) :- ( integer(N) -> at_most(X, N) ; at_least(N, X) ).
simple_relation(X #>= N) :- ( integer(N) -> at_least(X, N) ; at_most(N, X) ).
simple_relation(X #< N) :- ( integer(N) -> H is N-1, at_most(X, H) ; L is X+1, at_least(N, L) ).
simple_relation(X #> N) :- ( integer(N) -> L is N+1, at_least(X, L) ; H is X-1, at_most(N, H) ).
% same(X, Y): the two become one variable, and have the values of both already.
same(X, Y) :-
    ( X == Y -> narrow(X, [inf-sup]) ; fd_set(X, A), fd_set(Y, B), narrow(X, B), narrow(Y, A), after(X = Y) ).
% or the sum of Terms plus K is compared with 0. Terms are nonzero
% coefficients times distinct variables. A relation from the queue already
% has the form in which it waits.
linear(Goal, K, Terms) :-
    functor(Goal, Rel, 2),
    ( propagating -> compare_sum(Rel, K, Terms, Goal) ; propagation(compare_sum(Rel, K, Terms, _)) ).
compare_sum(Rel, K0, Terms, Form0) :-
    spans(Terms, K0, K, Spans),
    ( length(Terms, N), length(Spans, N) -> Form = Form0 ; true ),
    compare_spans(Rel, K, Spans, Form).
% A span is a term with its least and its greatest value. Variables with one
% value belong to the constant.
spans([], K, K, []).
spans([A*X|Ts], K0, K, Spans) :-
    (   get_attr(X, clpfd, [L-H0|More])
    ->  ( More == [] -> H = H0 ; set_max(More, H) ),
        (   L == H -> K1 is K0+A*L, spans(Ts, K1, K, Spans)
        ;   ( A > 0 -> scaled_end(A, L, Low), scaled_end(A, H, High) ; scaled_end(A, H, Low), scaled_end(A, L, High) ),
            Spans = [span(A, X, Low, High)|Rest], spans(Ts, K0, K, Rest)
        )
    ;   integer(X) -> K1 is K0+A*X, spans(Ts, K1, K, Spans)
    ;   narrow(X, [inf-sup]), Spans = [span(A, X, inf, sup)|Rest], spans(Ts, K0, K, Rest)
    ).
scaled_end(A, V, W) :- ( integer(V) -> W is A*V ; A > 0 -> W = V ; opposite(V, W) ).

compare_spans(#=, K, Spans, Form) :- equation(Spans, K, Form).
compare_spans(#\=, K, Spans, Form) :- disequation(Spans, K, Form).
compare_spans(#=<, K, Spans, Form) :- not_above(#=<, K, Spans, K, Form).
compare_spans(#<, K, Spans, Form) :- C is K+1, not_above(#<, C, Spans, K, Form).
compare_spans(#>=, K, Spans, Form) :- not_below(#>=, K, Spans, K, Form).
compare_spans(#>, K, Spans, Form) :- C is K-1, not_below(#>, C, Spans, K, Form).

% Of a disequation nothing follows before one variable is left.
disequation([], K, _) :- K =\= 0.
disequation([span(A, X, _, _)|Spans], K, Form) :-
    (   Spans == [] -> ( K mod A =:= 0 -> V is -K // A, except(X, V) ; true )
    ;   written(#\=, K, [span(A, X, _, _)|Spans], Form), open_spans([span(A, X, 0, 1)|Spans], Xs),
        ( current_prolog_flag(clpfd_monotonic, true) -> wait(Form, Xs) ; '$suspend'('$clpfd'(Form), Xs) )
    ).

not_above(Rel, K, Spans, K0, Form) :-
    trim_above(Spans, K, New, _), narrow_spans(Spans, New, _), high_total(New, K, High, 0, N),
    ( N =:= 0, High =< 0 -> true ; written(Rel, K0, Spans, Form), open_spans(New, Xs), '$suspend'(clpfd:Form, Xs) ).
not_below(Rel, K, Spans, K0, Form) :-
    trim_below(Spans, K, New, _), narrow_spans(Spans, New, _), low_total(New, K, Low, 0, N),
    ( N =:= 0, Low >= 0 -> true ; written(Rel, K0, Spans, Form), open_spans(New, Xs), '$suspend'(clpfd:Form, Xs) ).
open_spans([], []).
open_spans([span(_, X, L, H)|Spans], Xs) :- ( L == H -> Xs = Ys ; Xs = [X|Ys] ), open_spans(Spans, Ys).

% The sum of the spans and K is 0. Every integer combination is a multiple of
% the greatest common divisor of the coefficients.
equation([], K, _) :- K =:= 0.
equation([Span|Spans], K, Form) :-
    Span = span(A, X, _, _),
    (   Spans == [] -> K mod A =:= 0, V is -K // A, narrow(X, [V-V])
    ;   Spans = [span(B, Y, _, _)], abs(A) =:= abs(B)
    ->  K mod A =:= 0, S is -A // B, T is -K // B,
        (   S =:= 1, T =:= 0 -> same(X, Y)
        ;   transport(X, Y, S, T), written(#=, K, [Span|Spans], Form), wait(Form, [X, Y])
        )
    ;   divisor([Span|Spans], 0, D),
        (   D =:= 1 -> bounded_equation([Span|Spans], K, Form)
        ;   K mod D =:= 0, C is K // D, divided([Span|Spans], D, Smaller), bounded_equation(Smaller, C, _)
        )
    ).
divisor([], G, G).
divisor([span(A, _, _, _)|Spans], G, D) :- H is gcd(A, G), ( H =:= 1 -> D = H ; divisor(Spans, H, D) ).
divided([], _, []).
divided([span(A, X, L, H)|Spans], D, [span(B, X, M, I)|Rest]) :-
    B is A // D, ( integer(L) -> M is L // D ; M = L ), ( integer(H) -> I is H // D ; I = H ), divided(Spans, D, Rest).
% The ends of the domains are found on numbers alone. If an end falls into a
% gap of a domain, the domain ends elsewhere and the rest has to follow.
bounded_equation(Spans, K, Form) :-
    ( two_units(Spans, 0) -> Rounded = Spans ; rounded(Spans, 0, K, Rounded) ), balanced(Rounded, K, New), narrow_spans(Spans, New, Moved), written(#=, K, Spans, Form),
    ( Spans = [span(A, X, _, _), span(B, Y, _, _)] -> multiple(A, X, B, Y, K, Moved), multiple(B, Y, A, X, K, Moved) ; true ),
    ( Moved == yes, \+ given_up(Spans) -> queued(Form) ; open_spans(New, Xs), ( Xs == [] -> true ; '$suspend'(clpfd:Form, Xs) ) ).
% given_up(+Spans): one of the variables has changed so often that it tells nobody.
given_up([span(_, X, _, _)|Spans]) :-
    b_getval(clpfd_moves, Count-Moves), ( get_assoc(X, Moves, N), N > Count -> true ; given_up(Spans) ).
% The other terms are together a multiple of the divisor D of their
% coefficients. So X in the term A*X is congruent to a number R modulo D, and
% each interval of its domain begins and ends with such a value. If two
% coefficients are 1 or -1 this says nothing.
two_units([span(A, _, _, _)|Spans], N) :- ( abs(A) =:= 1 -> ( N =:= 1 -> true ; two_units(Spans, 1) ) ; two_units(Spans, N) ).
rounded([], _, _, []).
rounded([Span|Spans], Before, K, [New|News]) :-
    Span = span(A, X, _, _), divisor(Spans, Before, D),
    (   ( D =:= 1 ; D =:= 0 ) -> New = Span
    ;   inverse(A mod D, D, I), R is -K*I mod D, fd_set(X, Set0), congruent_values(Set0, R, D, Set), narrow(X, Set),
        Set = [Low-_|_], set_max(Set, High),
        ( A > 0 -> scaled_end(A, Low, L), scaled_end(A, High, H) ; scaled_end(A, High, L), scaled_end(A, Low, H) ), New = span(A, X, L, H)
    ),
    After is gcd(Before, A), rounded(Spans, After, K, News).
congruent_values([], _, _, []).
congruent_values([I|Is], R, D, Set) :-
    ( congruent(I, R, D, J) -> Set = [J|Rest] ; Set = Rest ), congruent_values(Is, R, D, Rest).
% inverse(+A, +M, -I): A*I is congruent to 1 modulo M.
inverse(A0, M, I) :- A is A0, ( A =:= 1 -> I = 1 ; B is M mod A, inverse(B, A, J), I is (1-M*J) // A mod M ).
balanced(Spans, K, New) :- trim_above(Spans, K, Spans1, _), balance_below(Spans1, K, New).
balance_below(Spans, K, New) :-
    trim_below(Spans, K, Spans1, Changed), ( Changed == yes -> balance_above(Spans1, K, New) ; New = Spans1 ).
balance_above(Spans, K, New) :-
    trim_above(Spans, K, Spans1, Changed), ( Changed == yes -> balance_below(Spans1, K, New) ; New = Spans1 ).

% The least values of the terms add up to Low, but for N of them that have
% none. A term can exceed its least value by no more than the sum of all
% stays below 0. If one term has no least value the others bound it alone.
trim_above(Spans, K, New, Changed) :-
    low_total(Spans, K, Low, 0, N), Slack is -Low,
    ( N =:= 0 -> Slack >= 0, lower_all(Spans, Slack, New, Changed) ; N =:= 1 -> lower_open(Spans, Slack, New, Changed) ; New = Spans ).
trim_below(Spans, K, New, Changed) :-
    high_total(Spans, K, High, 0, N), Slack is -High,
    ( N =:= 0 -> Slack =< 0, raise_all(Spans, Slack, New, Changed) ; N =:= 1 -> raise_open(Spans, Slack, New, Changed) ; New = Spans ).
low_total([], Sum, Sum, N, N).
low_total([span(_, _, L, _)|Spans], Sum0, Sum, N0, N) :-
    ( integer(L) -> Sum1 is Sum0+L, low_total(Spans, Sum1, Sum, N0, N) ; N1 is N0+1, low_total(Spans, Sum0, Sum, N1, N) ).
high_total([], Sum, Sum, N, N).
high_total([span(_, _, _, H)|Spans], Sum0, Sum, N0, N) :-
    ( integer(H) -> Sum1 is Sum0+H, high_total(Spans, Sum1, Sum, N0, N) ; N1 is N0+1, high_total(Spans, Sum0, Sum, N1, N) ).
lower_all([], _, [], _).
lower_all([Span|Spans], Slack, [New|News], Changed) :-
    Span = span(_, _, L, _), Max is L+Slack, lowered(Span, Max, New, Changed), lower_all(Spans, Slack, News, Changed).
lower_open([Span|Spans], Max, [New|News], Changed) :-
    Span = span(_, _, L, _),
    ( integer(L) -> New = Span, lower_open(Spans, Max, News, Changed) ; lowered(Span, Max, New, Changed), News = Spans ).
lowered(Span, Max, New, Changed) :-
    Span = span(A, X, L, H),
    (   integer(H), H =< Max -> New = Span
    ;   H1 is Max - Max mod abs(A), New = span(A, X, L, H1), ( integer(L) -> L =< H1 ; true ), Changed = yes
    ).
raise_all([], _, [], _).
raise_all([Span|Spans], Slack, [New|News], Changed) :-
    Span = span(_, _, _, H), Min is H+Slack, raised(Span, Min, New, Changed), raise_all(Spans, Slack, News, Changed).
raise_open([Span|Spans], Min, [New|News], Changed) :-
    Span = span(_, _, _, H),
    ( integer(H) -> New = Span, raise_open(Spans, Min, News, Changed) ; raised(Span, Min, New, Changed), News = Spans ).
raised(Span, Min, New, Changed) :-
    Span = span(A, X, L, H),
    (   integer(L), L >= Min -> New = Span
    ;   L1 is Min + -Min mod abs(A), New = span(A, X, L1, H), ( integer(H) -> L1 =< H ; true ), Changed = yes
    ).

narrow_spans([], [], _).
narrow_spans([span(_, _, L0, H0)|Spans], [span(A, X, L, H)|News], Moved) :-
    (   L == L0, H == H0 -> true
    ;   ( A > 0 -> divided_end(L, A, Low), divided_end(H, A, High) ; divided_end(H, A, Low), divided_end(L, A, High) ),
        fd_set(X, Set),
        (   Set = [_] -> change(X, [Low-High])
        ;   narrow(X, [Low-High]), fd_inf(X, Low), fd_sup(X, High) -> true
        ;   Moved = yes, narrow(X, [Low-High])
        )
    ),
    narrow_spans(Spans, News, Moved).
divided_end(E, A, V) :- ( integer(E) -> V is E // A ; A > 0 -> V = E ; opposite(E, V) ).

% narrow_sum(+Rel, +K, +Terms): what follows for the domains at present.
narrow_sum(Rel, K0, Terms) :-
    spans(Terms, K0, K, Spans), ( Rel == (#=) -> balanced(Spans, K, New) ; trim_above(Spans, K, New, _) ),
    ( Spans == [] -> ( Rel == (#=) -> K =:= 0 ; K =< 0 ) ; narrow_spans(Spans, New, _) ).

% If Y is a multiple of X but for a constant, a gap in one is a gap in the
% other. The multiples within an interval stay an interval.
multiple(A, X, B, Y, K, Moved) :-
    (   abs(B) =:= 1
    ->  S is -A*B, T is -K*B, fd_set(X, From), fd_set(Y, To),
        quotient_set(To, S, T, Values), set_intersection(From, Values, Back), ( From == Back -> true ; Moved = yes, change(X, Back) ),
        ( Back = [_] -> true ; product_set(Back, S, T, Image), set_intersection(To, Image, Common), ( To == Common -> true ; Moved = yes, change(Y, Common) ) )
    ;   true
    ).
product_set(Set, S, T, Values) :-
    ( S > 0 -> product_parts(Set, S, T, Values) ; fdset:affine(Set, -1, 0, Mirror), P is -S, product_parts(Mirror, P, T, Values) ).
product_parts([], _, _, []).
product_parts([L-H|Is], S, T, [A-B|Parts]) :-
    ( integer(L) -> A is S*L+T ; A = inf ), ( integer(H) -> B is S*H+T ; B = sup ), product_parts(Is, S, T, Parts).
quotient_set(Set, S, T, Values) :-
    (   S > 0 -> quotient_parts(Set, S, T, Parts), set_union(Parts, Values)
    ;   fdset:affine(Set, -1, 0, Mirror), P is -S, C is -T, quotient_set(Mirror, P, C, Values)
    ).
quotient_parts([], _, _, []).
quotient_parts([L-H|Is], S, T, Parts) :-
    ( integer(L) -> A is -((T-L) div S) ; A = inf ), ( integer(H) -> B is (H-T) div S ; B = sup ),
    ( fdset:before(B, A) -> Parts = Rest ; Parts = [[A-B]|Rest] ), quotient_parts(Is, S, T, Rest).

% Y = S*X + T is a bijection. The two domains meet in Y's coordinates, and
% the common values go back to X.
transport(X, Y, S, T) :-
    fd_set(X, From), fd_set(Y, To),
    fdset:affine(From, S, T, Image), set_intersection(Image, To, Common),
    ( Common == To -> true ; change(Y, Common) ),
    ( Common == Image -> true ; U is -S*T, fdset:affine(Common, S, U, Back), change(X, Back) ).

% written(+Rel, +K, +Spans, ?Goal): the relation with positive factors only,
% unless it is known already. The four orders are all written with #=<, but
% for X #>= Y. A long sum is a pair of lists.
written(Rel, K, Spans, Goal) :-
    (   nonvar(Goal) -> true
    ;   length(Spans, N), N > 200 -> factors(Spans, Cs, Xs), C is -K, Goal = scalar_product(Cs, Xs, Rel, C)
    ;   ( current_prolog_flag(clpfd_monotonic, true) -> Mode = wrapped ; Mode = plain ),
        sides(Spans, Mode, none, L, none, R),
        (   not_above_zero(Rel, K, L, R, K1, L1, R1)
        ->  (   bare(L1), bare(R1), L1 \== none, R1 \== none
            ->  ( K1 =:= 0 -> Goal = (R1 #>= L1) ; C is -K1, Goal = (L1 #=< R1+C) )
            ;   with_constant(L1, R1, K1, Left, Right), Goal = (Left #=< Right)
            )
        ;   with_constant(L, R, K, Left, Right),
            ( Rel == (#=), bare(Left), \+ bare(Right) -> Goal = (Right #= Left) ; Goal =.. [Rel, Left, Right] )
        )
    ).
% not_above_zero(+Rel, +K, +L, +R, -K1, -L1, -R1): L-R+K Rel 0 is the same as L1-R1+K1 #=< 0.
not_above_zero(#=<, K, L, R, K, L, R).
not_above_zero(#<, K, L, R, K1, L, R) :- K1 is K+1.
not_above_zero(#>=, K, L, R, K1, R, L) :- K1 is -K.
not_above_zero(#>, K, L, R, K1, R, L) :- K1 is 1-K.
with_constant(L, R, K, Left, Right) :-
    (   R == none -> Left = L, Right is -K
    ;   L == none -> Left = K, Right = R
    ;   K > 0 -> Left = L+K, Right = R
    ;   K < 0 -> Left = L, C is -K, Right = R+C
    ;   Left = L, Right = R
    ).
factors([], [], []).
factors([span(A, X, _, _)|Spans], [A|As], [X|Xs]) :- factors(Spans, As, Xs).
sides([], _, L, L, R, R).
sides([span(A, X, _, _)|Spans], Mode, L0, L, R0, R) :-
    ( Mode == wrapped -> V = #(X) ; V = X ),
    (   A > 0 -> ( A =:= 1 -> T = V ; T = A*V ), plus_term(L0, T, L1), sides(Spans, Mode, L1, L, R0, R)
    ;   ( A =:= -1 -> T = V ; B is -A, T = B*V ), plus_term(R0, T, R1), sides(Spans, Mode, L0, L, R1, R)
    ).
plus_term(S, T, Sum) :- ( S == none -> Sum = T ; Sum = S+T ).
bare(E) :- ( simple(E) -> true ; E = #(_) ).

% ---- Reading expressions ---------------------------------------------

% The result of one operation is compared with an integer or a variable as
% it is. In a longer expression it gets a variable of its own.
read_relation(Goal) :-
    Goal =.. [Rel, A, B], term_variables(Goal, Xs),
    (   not_at_distance(Goal, E, N) -> M is -N, read_relation(E #\= N), ( N =:= 0 -> true ; read_relation(E #\= M) )
    ;   operation_with(A, Rel, B, Op, X, Y, Z) -> operate(Op, X, Y, Rel, Z)
    ;   mirrored(Rel, Mirrored), operation_with(B, Mirrored, A, Op, X, Y, Z) -> operate(Op, X, Y, Mirrored, Z)
    ;   terms(A, 1, 0, K0, Ts, Us, post), terms(B, -1, K0, K, Us, [], post),
        merged(Ts, Terms), compare_sum(Rel, K, Terms, _)
    ),
    narrow_all(Xs, [inf-sup]).
% abs(E) differs from N if E differs from N and -N. For a sum E both only have
% to wait until one variable is left.
not_at_distance(A #\= B, E, N) :- ( absolute(A, E), N = B ; absolute(B, E), N = A ), integer(N), N >= 0, !, reducible(E, 400).
absolute(A, E) :- nonvar(A), A = abs(E).
mirrored(#=, #=).
mirrored(#\=, #\=).
mirrored(#<, #>).
mirrored(#>, #<).
mirrored(#=<, #>=).
mirrored(#>=, #=<).
operation_with(E, Rel, Other, Op, X, Y, Z) :-
    value_of(Other, Z), ( Rel == (#=) ; integer(Z) ), nonvar(E),
    (   power(E, X, Y) -> Op = (^)
    ;   operation(E, Op, A, B), argument(A, X), argument(B, Y),
        \+ ( Op == (*), ( integer(X) ; integer(Y) ) )
    ), !.
% value_of(+Expr, -X): Expr is the integer or variable X.
value_of(E, X) :-
    (   var(E) -> variable_of(E), X = E
    ;   integer(E) -> X = E
    ;   wrapper(E, X)
    ).
variable_of(X) :-
    ( current_prolog_flag(clpfd_monotonic, true), \+ fd_var(X) -> instantiation_error(X) ; true ).
wrapper(#(X), X) :- ( simple(X) -> true ; type_error(integer, X) ).
wrapper(?(X), X) :- ( simple(X) -> true ; type_error(integer, X) ).
% power(+Expr, -X, -N): a product of the same variable is a power, whose sign is known.
power(A*B, X, N) :- factor(A, X, M), factor(B, Y, K), X == Y, N is M+K.
factor(E, X, N) :-
    ( value_of(E, X) -> var(X), N = 1 ; E = A^N -> integer(N), N > 0, value_of(A, X), var(X) ; power(E, X, N) ).
argument(E, X) :- ( value_of(E, X) -> true ; terms(E, 1, 0, K, Ts, [], post), variable_for(Ts, K, X) ).
variable_for(Ts, K, X) :-
    merged(Ts, Terms),
    (   Terms == [] -> X = K
    ;   Terms = [1*Y], K =:= 0 -> X = Y
    ;   append_term(Terms, -1*X, Equation), compare_sum(#=, K, Equation, _)
    ).
append_term([], T, [T]).
append_term([T0|Ts], T, [T0|Us]) :- append_term(Ts, T, Us).

% terms(+Expr, +F, +K0, -K, -Terms, ?Rest, +Use): F*Expr is K-K0 plus the
% sum of Terms up to Rest. Use tells what an operation stands for: post
% makes a variable, set(Doubt) the set of its values.
terms(E, F, K0, K, Ts, Us, Use) :-
    (   var(E) -> variable_of(E), K = K0, Ts = [F*E|Us]
    ;   integer(E) -> K is K0+F*E, Ts = Us
    ;   linear_form(E) -> sum_terms(E, F, K0, K, Ts, Us, Use)
    ;   operation(E, Op, A, B) -> operation_terms(Use, Op, A, B, F, K0, K, Ts, Us)
    ;   domain_error(clpfd_expression, E)
    ).
linear_form(_+_).
linear_form(_-_).
linear_form(-_).
linear_form(\_).
linear_form(_*_).
linear_form(#(_)).
linear_form(?(_)).
sum_terms(A+B, F, K0, K, Ts, Us, Use) :- terms(A, F, K0, K1, Ts, Vs, Use), terms(B, F, K1, K, Vs, Us, Use).
sum_terms(A-B, F, K0, K, Ts, Us, Use) :- G is -F, terms(A, F, K0, K1, Ts, Vs, Use), terms(B, G, K1, K, Vs, Us, Use).
sum_terms(-A, F, K0, K, Ts, Us, Use) :- G is -F, terms(A, G, K0, K, Ts, Us, Use).
sum_terms(\A, F, K0, K, Ts, Us, Use) :- G is -F, K1 is K0-F, terms(A, G, K1, K, Ts, Us, Use).
sum_terms(#(X), F, K0, K, Ts, Us, _) :- wrapped_term(#(X), F, K0, K, Ts, Us).
sum_terms(?(X), F, K0, K, Ts, Us, _) :- wrapped_term(?(X), F, K0, K, Ts, Us).
sum_terms(A*B, F, K0, K, Ts, Us, Use) :-
    (   power(A*B, X, N) -> operation_terms(Use, ^, X, N, F, K0, K, Ts, Us)
    ;   terms(A, 1, 0, KA, As, [], Use), terms(B, 1, 0, KB, Bs, [], Use),
        (   As == [] -> scaled(Bs, KB, KA, F, K0, K, Ts, Us)
        ;   Bs == [] -> scaled(As, KA, KB, F, K0, K, Ts, Us)
        ;   product_terms(Use, KA, As, KB, Bs, F, K0, K, Ts, Us)
        )
    ).
wrapped_term(E, F, K0, K, Ts, Us) :-
    wrapper(E, X), ( integer(X) -> K is K0+F*X, Ts = Us ; K = K0, Ts = [F*X|Us] ).
scaled(Terms, C, By, F, K0, K, Ts, Us) :- G is F*By, K is K0+G*C, scale(Terms, G, Ts, Us).
scale([], _, Us, Us).
scale([A*X|Ts0], G, [B*X|Ts], Us) :- B is A*G, scale(Ts0, G, Ts, Us).

product_terms(post, KA, As, KB, Bs, F, K0, K0, [F*Z|Us], Us) :-
    variable_for(As, KA, X), variable_for(Bs, KB, Y), operate(*, X, Y, #=, Z).
product_terms(set(Doubt), KA, As, KB, Bs, F, K0, K, Ts, Us) :-
    merged(As, Ps), merged(Bs, Qs), sum_set(Ps, KA, A), sum_set(Qs, KB, B),
    (   A = [V-W], V == W -> scaled(Bs, KB, V, F, K0, K, Ts, Us)
    ;   B = [V-W], V == W -> scaled(As, KA, V, F, K0, K, Ts, Us)
    ;   K = K0, Ts = [F*Set|Us], image(*, _, _, A, B, Set, Doubt)
    ).
operation_terms(post, Op, A, B, F, K0, K0, [F*Z|Us], Us) :- argument(A, X), argument(B, Y), operate(Op, X, Y, #=, Z).
operation_terms(set(Doubt), Op, A, B, F, K0, K, Ts, Us) :-
    value_of(A, X), value_of(B, Y), simpler(Op, X, Y, E), !, terms(E, F, K0, K, Ts, Us, set(Doubt)).
operation_terms(set(Doubt), Op, A, B, F, K0, K0, [F*Set|Us], Us) :-
    set_of(A, X, Doubt, P), set_of(B, Y, Doubt, Q), image(Op, X, Y, P, Q, Set, Doubt).

% merged(+Terms, -Merged): equal variables together, without zero coefficients.
merged(Ts, Us) :-
    (   term_variables(Ts, Xs), length(Xs, N), length(Ts, N), \+ zero_term(Ts) -> Us = Ts
    ;   keyed(Ts, Pairs, Us, Rest), keysort(Pairs, Sorted), sums(Sorted, Rest)
    ).
zero_term([A*_|Ts]) :- ( A =:= 0 -> true ; zero_term(Ts) ).
keyed([], [], Us, Us).
keyed([A*X|Ts], Pairs, Us, Rest) :-
    (   var(X) -> Pairs = [X-A|More], keyed(Ts, More, Us, Rest)
    ;   Us = [A*X|Vs], keyed(Ts, Pairs, Vs, Rest)
    ).
sums([], []).
sums([X-A|Pairs], Us) :- same_key(Pairs, X, A, Sum, More), ( Sum =:= 0 -> Us = Vs ; Us = [Sum*X|Vs] ), sums(More, Vs).
same_key(Pairs, X, Sum0, Sum, More) :-
    ( Pairs = [Y-B|Rest], Y == X -> Sum1 is Sum0+B, same_key(Rest, X, Sum1, Sum, More) ; Sum = Sum0, More = Pairs ).

% ---- Operations that are not linear ----------------------------------

operation(A*B, *, A, B).
operation(A^B, ^, A, B).
operation(min(A,B), min, A, B).
operation(max(A,B), max, A, B).
operation(abs(A), abs, A, 0).
operation(A//B, //, A, B).
operation(A div B, div, A, B).
operation(A mod B, mod, A, B).
operation(A rem B, rem, A, B).
operation(A/\B, /\, A, B).
operation(A\/B, \/, A, B).
operation(xor(A,B), xor, A, B).
operation(A<<B, <<, A, B).
operation(A>>B, >>, A, B).
operation(msb(A), msb, A, 0).
operation(lsb(A), lsb, A, 0).
operation(popcount(A), popcount, A, 0).

% value(+Op, +A, +B, -C): there is none if the operation is not defined.
value(*, A, B, C) :- C is A*B.
value(^, A, B, C) :- ( B >= 0 -> C is A^B ; abs(A) =:= 1, C is A^(B mod 2) ).
value(min, A, B, C) :- C is min(A, B).
value(max, A, B, C) :- C is max(A, B).
value(abs, A, _, C) :- C is abs(A).
value(//, A, B, C) :- B =\= 0, C is A // B.
value(div, A, B, C) :- B =\= 0, C is A div B.
value(mod, A, B, C) :- B =\= 0, C is A mod B.
value(rem, A, B, C) :- B =\= 0, C is A rem B.
value(/\, A, B, C) :- C is A /\ B.
value(\/, A, B, C) :- C is A \/ B.
value(xor, A, B, C) :- C is A xor B.
value(<<, A, B, C) :- C is A << B.
value(>>, A, B, C) :- C is A >> B.
value(msb, A, _, C) :- A > 0, C is msb(A).
value(lsb, A, _, C) :- A > 0, C is lsb(A).
value(popcount, A, _, C) :- A >= 0, C is popcount(A).

% defined(+Op, +A, +B, -A1, -B1): without arguments that never have a value.
defined(Op, A, B, A1, B1) :-
    (   divides(Op) -> A1 = A, set_without(B, 0, B1)
    ;   Op == (^)
    ->  set_intersection(B, [0-sup], N), set_intersection(A, [-1 - -1, 1-1], One),
        ( One == [] -> A1 = A, B1 = N ; N == [] -> A1 = One, B1 = B ; A1 = A, B1 = B )
    ;   least_argument(Op, Least) -> set_intersection(A, [Least-sup], A1), B1 = B
    ;   A1 = A, B1 = B
    ).
divides(//).
divides(div).
divides(mod).
divides(rem).
least_argument(msb, 1).
least_argument(lsb, 1).
least_argument(popcount, 0).

% operate(+Op, +X, +Y, +Rel, +Z): X Op Y is in the relation Rel to Z, an
% integer or, if they are equal, a variable. Small domains keep exactly the
% values that occur in a solution. The pattern of the variables goes along,
% for X mod X #= Y has fewer solutions than X mod Z #= Y.
operate(Op, X, Y, Rel, Z) :-
    (   X == Y, by_itself(Op, V) -> holds(X #\= 0), Goal =.. [Rel, V, Z], read_relation(Goal)
    ;   simpler(Op, X, Y, E) -> Goal =.. [Rel, E, Z], read_relation(Goal)
    ;   Rel == (#=), Op == (*), ( Z == X ; Z == Y ) -> one_or_zero(Z, X, Y)
    ;   fd_set(X, A0), fd_set(Y, B0), defined(Op, A0, B0, A, B),
        ( Rel == (#=) -> fd_set(Z, C), R = Z ; K is -Z, solved(Rel, 1, K, C) ),
        operation(E, Op, X, Y), Goal =.. [Rel, E, Z], term_variables(Goal, Vars),
        (   exactly(Op, X, Y, R, A, B, C, A1, B1, C1)
        ->  narrow_operation(X, Y, Rel, Z, A1, B1, C1), open_ones(Vars, Open),
            (   Open \= [_,_|_] -> true
            ;   simpler(Op, X, Y, _) -> operate(Op, X, Y, Rel, Z)
            ;   waiting_operation(Goal, Form), wait(Form, Open)
            )
        ;   waiting_operation(Goal, Form), wait(Form, Vars),
            remaining(Op, A, B, C, A1, B1, C1), narrow_operation(X, Y, Rel, Z, A1, B1, C1)
        )
    ).
narrow_operation(X, Y, Rel, Z, A, B, C) :-
    narrow(X, A), narrow(Y, B), ( Rel == (#=) -> narrow(Z, C) ; C \== [] ).
exactly(Op, X, Y, Z, A, B, C, A1, B1, C1) :-
    (   extremum(Op) -> X \== Y, X \== Z, Y \== Z, remaining(Op, A, B, C, A1, B1, C1)
    ;   small(A, B), copy_term_nat(X-Y-Z, Pattern), solutions(Op, Pattern, A, B, C, A1, B1, C1)
    ).
% by_itself(+Op, -Value): what a number that is not 0 gives with itself.
by_itself(//, 1).
by_itself(div, 1).
by_itself(mod, 0).
by_itself(rem, 0).
% simpler(+Op, +X, +Y, -Expr): by now the operation is another expression.
simpler(Op, X, Y, E) :- X == Y, by_itself(Op, E), nonzero(X).
simpler(*, X, Y, E) :- ( fixed(X, V) -> E = V*Y ; fixed(Y, V) -> E = V*X ; X == Y, E = X^2 ).
simpler(^, X, Y, E) :- ( fixed(Y, V) -> ( V =:= 0 -> E = 1 ; V =:= 1, E = X ) ; fixed(X, 1), E = 1 ).
simpler(min, X, Y, E) :- ( X == Y -> E = X ; not_above(X, Y) -> E = X ; not_above(Y, X), E = Y ).
simpler(max, X, Y, E) :- ( X == Y -> E = X ; not_above(X, Y) -> E = Y ; not_above(Y, X), E = X ).
simpler(abs, X, _, E) :- ( not_above(0, X) -> E = X ; not_above(X, 0), E = -X ).
simpler(rem, X, Y, X) :- absolute_ends(X, _, High), absolute_ends(Y, Low, _), integer(High), High < Low.
simpler(mod, X, Y, X) :-
    ( not_above(0, X) -> fd_sup(X, H), fd_inf(Y, L), integer(H), integer(L), H < L
    ; not_above(X, 0), fd_inf(X, L), fd_sup(Y, H), integer(H), integer(L), H < L ).
simpler(//, X, Y, E) :- by_unit(X, Y, E).
simpler(div, X, Y, E) :- by_unit(X, Y, E).
simpler(<<, X, Y, E) :- fixed(Y, N), shifted(X, N, E).
simpler(>>, X, Y, E) :- fixed(Y, N), M is -N, shifted(X, M, E).
by_unit(X, Y, E) :- fixed(Y, V), abs(V) =:= 1, E = V*X.
not_above(X, Y) :- fd_sup(X, High), integer(High), fd_inf(Y, Low), integer(Low), High =< Low.
absolute_ends(X, Low, High) :-
    fd_inf(X, L), fd_sup(X, H),
    ( below_zero(H) -> opposite(H, Low) ; \+ below_zero(L) -> Low = L ; Low = 0 ),
    ( integer(L), integer(H) -> High is max(-L, H) ; High = sup ).
shifted(X, N, E) :- ( N >= 0 -> P is 1<<N, E = P*X ; P is 1<<(-N), E = X div P ).
one_or_zero(Z, X, Y) :- ( Z == X -> holds(X #= 0 #\/ Y #= 1) ; holds(Y #= 0 #\/ X #= 1) ).
waiting_operation(Goal, Form) :-
    ( current_prolog_flag(clpfd_monotonic, true) -> wrapped(Goal, Form) ; Form = Goal ).
wrapped(E, F) :-
    ( var(E) -> F = #(E) ; compound(E), E \= #(_) -> E =.. [Op|Es], wrapped_all(Es, Fs), F =.. [Op|Fs] ; F = E ).
wrapped_all([], []).
wrapped_all([E|Es], [F|Fs]) :- wrapped(E, F), wrapped_all(Es, Fs).

small(A, B) :- set_size(A, M), integer(M), set_size(B, N), integer(N), M*N =< 30.
extremum(abs).
extremum(min).
extremum(max).
solutions(Op, P-Q-R, A, B, C, A1, B1, C1) :-
    findall(P-Q-R, ( fdset:element_of(A, P), fdset:element_of(B, Q), value(Op, P, Q, V), V = R, fdset:has_element(C, R) ), Rows),
    split(Rows, Ps, Qs, Rs), values_set(Ps, A1), values_set(Qs, B1), values_set(Rs, C1).
split([], [], [], []).
split([P-Q-R|Rows], [P|Ps], [Q|Qs], [R|Rs]) :- split(Rows, Ps, Qs, Rs).
values_set(Values, Set) :- sort(Values, Sorted), fdset:of_sorted(Sorted, Set).

% image(+Op, ?X, ?Y, +A, +B, -C, ?Doubt): the values of the operation. Doubt
% is bound to maybe if some arguments have none. X and Y tell if both are
% the same variable.
image(Op, X, Y, A0, B0, C, Doubt) :-
    defined(Op, A0, B0, A, B),
    ( A0 == A, B0 == B, \+ partial_power(Op, A, B) -> true ; Doubt = maybe ),
    (   ( A == [] ; B == [] ) -> C = []
    ;   small(A, B), \+ extremum(Op) -> ( X == Y -> P = Q ; true ), solutions(Op, P-Q-_, A, B, [inf-sup], _, _, C)
    ;   remaining(Op, A, B, [inf-sup], _, _, C) -> true
    ;   C = []
    ).
partial_power(^, A, [Low-_|_]) :- ( Low == inf -> true ; Low < 0 ), \+ set_intersection(A, [-1 - -1, 1-1], A).

% remaining(+Op, +A, +B, +C, -A1, -B1, -C1): what may remain of the domains.
remaining(abs, A, B, C, A1, B, C1) :- !,
    set_intersection(A, [0-sup], P), set_intersection(A, [inf-0], N0), fdset:affine(N0, -1, 0, N),
    set_union(P, N, V), set_intersection(C, V, C1),
    fdset:affine(C1, -1, 0, M), set_union(C1, M, A1).
remaining(min, A, B, C, A1, B1, C1) :- !,
    set_max(A, M), set_max(B, N), up_to(A, N, P), up_to(B, M, Q),
    set_union(P, Q, V), set_intersection(C, V, C1),
    minimum_argument(B, N, C1, A1), minimum_argument(A, M, C1, B1).
remaining(max, A, B, C, A1, B1, C1) :- !,
    fdset:affine(A, -1, 0, P), fdset:affine(B, -1, 0, Q), fdset:affine(C, -1, 0, R),
    remaining(min, P, Q, R, P1, Q1, R1),
    fdset:affine(P1, -1, 0, A1), fdset:affine(Q1, -1, 0, B1), fdset:affine(R1, -1, 0, C1).
remaining(Op, A, B, C, A1, B1, C1) :-
    findall(case(X, Y, Z), case(Op, A, B, C, X, Y, Z), Cases),
    Cases = [_|_], case_sets(Cases, As, Bs, Cs),
    set_union(As, A1), set_union(Bs, B1), set_union(Cs, C1).
case_sets([], [], [], []).
case_sets([case(X,Y,Z)|Cases], [X|Xs], [Y|Ys], [Z|Zs]) :- case_sets(Cases, Xs, Ys, Zs).
up_to(Set, End, Part) :- ( integer(End) -> set_intersection(Set, [inf-End], Part) ; Part = Set ).
% The one argument is the minimum itself, or not less than one of the other.
minimum_argument(Other, Max, Minima, Set) :-
    up_to(Minima, Max, Own), set_intersection(Minima, Other, Others),
    ( Others = [Low-_|_] -> set_union(Own, [Low-sup], Set) ; Set = Own ).

% An operation falls into cases by the signs of its arguments. In each of
% them X, Y and Z are SX, SY and SZ times numbers for which a rule on
% intervals holds. Those for X start at Least, those for Y at 1, and the
% rule tells where those for Z start.
case(*, A, B, C, [0-0], B, [0-0]) :- fdset:has_element(C, 0), fdset:has_element(A, 0).
case(*, A, B, C, A, [0-0], [0-0]) :- fdset:has_element(C, 0), fdset:has_element(B, 0).
case(^, A, B, C, A, [0-0], [1-1]) :- fdset:has_element(C, 1), fdset:has_element(B, 0).
case(^, A, B, C, [0-0], B1, [0-0]) :-
    fdset:has_element(C, 0), fdset:has_element(A, 0), set_intersection(B, [1-sup], B1), B1 \== [].
case(^, A, B, C, [1-1], [inf - -1], [1-1]) :- fdset:has_element(C, 1), negative_power(A, 1, B).
case(^, A, B, C, [-1 - -1], [inf - -1], Z) :-
    negative_power(A, -1, B), set_intersection(C, [-1 - -1, 1-1], Z), Z \== [].
case(Op, A, B, C, X, Y, Z) :-
    signs(Op, SX, SY, SZ, Least, Rule),
    least_value(Rule, Least, LeastZ), part(A, SX, Least, I), part(B, SY, 1, J), part(C, SZ, LeastZ, K),
    rule(Rule, I, J, K, I1, J1, K1),
    fdset:affine([I1], SX, 0, X), fdset:affine([J1], SY, 0, Y), fdset:affine([K1], SZ, 0, Z).
case(Op, A, B, C, X, B, Z) :- bits(Op, A, B, C, X, Z).
negative_power(A, Base, [Low-_|_]) :- fdset:has_element(A, Base), ( Low == inf -> true ; Low < 0 ).
least_value(product, _, 1).
least_value(quotient, LeastX, L) :- ( LeastX == inf -> L = inf ; L = 0 ).
least_value(remainder, _, 0).
least_value(power(_, _), _, 1).
signs(*, 1, 1, 1, 1, product).
signs(*, 1, -1, -1, 1, product).
signs(*, -1, 1, -1, 1, product).
signs(*, -1, -1, 1, 1, product).
signs(//, 1, 1, 1, 0, quotient).
signs(//, 1, -1, -1, 0, quotient).
signs(//, -1, 1, -1, 1, quotient).
signs(//, -1, -1, 1, 1, quotient).
signs(div, 1, 1, 1, inf, quotient).
signs(div, -1, -1, 1, inf, quotient).
signs(mod, 1, 1, 1, inf, remainder).
signs(mod, -1, -1, -1, inf, remainder).
signs(rem, 1, 1, 1, 0, remainder).
signs(rem, 1, -1, 1, 0, remainder).
signs(rem, -1, 1, -1, 1, remainder).
signs(rem, -1, -1, -1, 1, remainder).
signs(^, 1, 1, 1, 1, power(1, 1)).
signs(^, -1, 1, 1, 1, power(2, 2)).
signs(^, -1, 1, -1, 1, power(1, 2)).
part(Set, Sign, Least, Low-High) :-
    fdset:affine(Set, Sign, 0, Image), set_intersection(Image, [Least-sup], [Low-H|More]),
    ( More == [] -> High = H ; set_max(More, High) ).

% rule(+Rule, +X, +Y, +Z, -X1, -Y1, -Z1) on intervals, with Y from 1 on.
rule(product, X, Y, Z, X1, Y1, Z1) :-
    X = XL-XH, Y = YL-YH,
    times(XL, YL, L), times(XH, YH, H), meet(Z, L-H, Z1),
    quotients(Z1, Y, X, X1), quotients(Z1, X1, Y, Y1).
rule(quotient, X, Y, Z, X1, Y1, Z1) :-
    X = XL-XH, Y = YL-YH,
    ( below_zero(XL) -> over(XL, YL, L) ; over(XL, YH, L) ),
    ( below_zero(XH) -> over(XH, YH, H) ; over(XH, YL, H) ),
    meet(Z, L-H, Z1), Z1 = ZL-ZH, add(ZH, 1, ZN),
    ( below_zero(ZL) -> times(YH, ZL, P) ; times(YL, ZL, P) ),
    ( below_zero(ZN) -> times(YL, ZN, Q0) ; times(YH, ZN, Q0) ), add(Q0, -1, Q),
    meet(X, P-Q, X1), divisor_range(X1, Z1, D), meet(Y, D, Y1).
rule(remainder, X, Y, Z, X1, Y1, Z1) :-
    X = XL-XH, Y = _-YH, add(YH, -1, Max),
    ( \+ below_zero(XL), fdset:before(XH, Max) -> H = XH ; H = Max ),
    meet(Z, 0-H, Z2), Z2 = RL-_, add(RL, 1, Least), meet(Y, Least-sup, Y1), Y1 = DL-DH,
    ( below_zero(XL) -> over(XL, DL, QL) ; over(XL, DH, QL) ),
    ( below_zero(XH) -> over(XH, DH, QH) ; over(XH, DL, QH) ),
    ( below_zero(QL) -> times(DH, QL, PL) ; times(DL, QL, PL) ),
    ( below_zero(QH) -> times(DL, QH, PH) ; times(DH, QH, PH) ),
    ( QL == QH, integer(QL) -> opposite(PL, PN), opposite(PH, PM), add(XL, PM, RL1), add(XH, PN, RH1), meet(Z2, RL1-RH1, Z1) ; Z1 = Z2 ),
    Z1 = ZL-ZH,
    (   DL == DH, integer(DL)
    ->  ( integer(XL) -> L is -((ZH-XL) div DL)*DL+ZL ; L = inf ), ( integer(XH) -> U is (XH-ZL) div DL*DL+ZH ; U = sup )
    ;   add(PL, ZL, L), add(PH, ZH, U)
    ),
    meet(X, L-U, X2), ( DL == DH, ZL == ZH, integer(DL) -> congruent(X2, ZL, DL, X1) ; X1 = X2 ).
rule(power(First, Step), X, Y0, Z, X1, Y1, Z1) :-
    stepped(Y0, First, Step, Y), X = XL-XH, Y = YL-YH,
    power_end(XL, YL, low, L), power_end(XH, YH, high, H), meet(Z, L-H, Z1), Z1 = ZL-ZH,
    root_up(ZL, YH, RL), root_down(ZH, YL, RH), meet(X, RL-RH, X1), X1 = BL-BH,
    log_up(ZL, BH, EL), log_down(ZH, BL, EH), meet(Y, EL-EH, Y1).

% The bits of numbers that are not negative.
bits(msb, A, _, C, [L-H], Z) :-
    A = [AL-_|_], set_max(A, AH), value(msb, AL, 0, Low), ( integer(AH) -> value(msb, AH, 0, High) ; High = sup ),
    set_intersection(C, [Low-High], Z), Z = [ZL-_|_], set_max(Z, ZH),
    two_to(ZL, L), ( integer(ZH), ZH < 4096 -> H is (2<<ZH)-1 ; H = sup ).
bits(lsb, A, _, C, [L-sup], Z) :- bit_count(A, C, 0, Z), Z = [ZL-_|_], two_to(ZL, L).
bits(popcount, A, _, C, [L-sup], Z) :- bit_count(A, C, 1, Z), Z = [ZL-_|_], two_to(ZL, P), L is P-1.
bits(/\, A, B, C, A, Z) :-
    A = [AL-_|_], B = [BL-_|_], set_max(A, AH), set_max(B, BH),
    (   below_zero(AL) -> ( below_zero(BL) -> Limit = inf-sup ; Limit = 0-BH )
    ;   below_zero(BL) -> Limit = 0-AH
    ;   fdset:lower(AH, BH, H), Limit = 0-H
    ),
    set_intersection(C, [Limit], Z).
bits(\/, A, B, C, A, Z) :- union_bits(A, B, Low, High), set_intersection(C, [Low-High], Z).
bits(xor, A, B, C, A, Z) :- union_bits(A, B, Low, High), ( Low == inf -> L = inf ; L = 0 ), set_intersection(C, [L-High], Z).
bits(<<, A, _, C, A, C).
bits(>>, A, _, C, A, C).
% A lower bound for a power of two that does not outgrow the memory.
two_to(N, P) :- P is 1<<min(N, 4096).
bit_count(A, C, More, Z) :-
    set_max(A, AH), ( integer(AH), AH > 0 -> High is msb(AH)+More ; integer(AH) -> High = 0 ; High = sup ),
    set_intersection(C, [0-High], Z).
union_bits(A, B, Low, High) :-
    A = [AL-_|_], B = [BL-_|_], set_max(A, AH), set_max(B, BH),
    (   ( below_zero(AL) ; below_zero(BL) ) -> Low = inf, High = sup
    ;   fdset:higher(AL, BL, Low), fdset:higher(AH, BH, M),
        ( M == sup -> High = sup ; M =:= 0 -> High = 0 ; High is (2<<msb(M))-1 )
    ).

% The ends of intervals: integers, inf and sup.
below_zero(X) :- ( integer(X) -> X < 0 ; X == inf ).
opposite(X, Y) :- ( integer(X) -> Y is -X ; X == inf -> Y = sup ; Y = inf ).
add(X, Y, Z) :- ( integer(X) -> ( integer(Y) -> Z is X+Y ; Z = Y ) ; Z = X ).
times(X, Y, Z) :-
    (   integer(X), integer(Y) -> Z is X*Y
    ;   ( X == 0 ; Y == 0 ) -> Z = 0
    ;   ( below_zero(X) -> \+ below_zero(Y) ; below_zero(Y) ) -> Z = inf
    ;   Z = sup
    ).
% over(+X, +Y, -Z): X divided by Y, from 1 to sup, rounded down.
over(X, Y, Z) :- ( integer(X) -> ( integer(Y) -> Z is X div Y ; X < 0 -> Z = -1 ; Z = 0 ) ; Z = X ).
meet(A-B, C-D, L-H) :- fdset:higher(A, C, L), fdset:lower(B, D, H), \+ fdset:before(H, L).
% X times a number of Y, from 1 on, is in Z.
quotients(ZL-ZH, YL-YH, X, X1) :-
    opposite(ZL, N), over(N, YH, M), opposite(M, L), over(ZH, YL, H), meet(X, L-H, X1).
% The Y for which X div Y is in Z. For negative X the quotient is -Q with
% (Q-1)*Y < -X and -X =< Q*Y.
divisor_range(XL-XH, ZL-ZH, L-H) :-
    (   \+ below_zero(ZL), \+ below_zero(XL)
    ->  add(ZH, 1, N), over(XL, N, L0), add(L0, 1, L), ( ZL == 0 -> H = sup ; over(XH, ZL, H) )
    ;   below_zero(ZH), below_zero(XH)
    ->  opposite(ZL, Q), over(XH, Q, M), opposite(M, L),
        ( ZH == -1 -> H = sup ; opposite(XL, P), add(P, -1, P1), opposite(ZH, Q0), add(Q0, -1, Q1), over(P1, Q1, H) )
    ;   L = 1, H = sup
    ).
% The first and the last number that leaves the remainder R.
congruent(XL-XH, R, D, L-H) :-
    ( integer(XL) -> L is XL+(R-XL) mod D ; L = XL ), ( integer(XH) -> H is XH-(XH-R) mod D ; H = XH ),
    \+ fdset:before(H, L).
% The exponents First, First+Step and so on.
stepped(YL-YH, First, Step, L-H) :-
    L is YL+(First-YL) mod Step, ( integer(YH) -> H is YH-(YH-First) mod Step ; H = YH ), \+ fdset:before(H, L).
% A power of more than so many bits counts as unbounded. Otherwise the
% numbers could outgrow the memory before a chase is noticed.
power_end(X, Y, End, Z) :-
    (   X == 1 -> Z = 1
    ;   integer(X), integer(Y), Y*(msb(X)+1) =< 4096 -> Z is X^Y
    ;   End == low -> Z = 2
    ;   Z = sup
    ).
% root_down(+Z, +Y, -X): the greatest X with X^Y =< Z. root_up: the least with X^Y >= Z.
root_down(Z, Y, X) :-
    ( Z == sup -> X = sup ; Y > msb(Z) -> X = 1 ; High is 2<<(msb(Z)//Y), root_between(1, High, Z, Y, X) ).
root_between(L, H, Z, Y, X) :-
    ( H-L =< 1 -> X = L ; M is (L+H)//2, ( M^Y =< Z -> root_between(M, H, Z, Y, X) ; root_between(L, M, Z, Y, X) ) ).
root_up(Z, Y, X) :- ( Z =< 1 -> X = 1 ; Y == sup -> X = 2 ; Z1 is Z-1, root_down(Z1, Y, X1), X is X1+1 ).
% log_down(+Z, +X, -Y): the greatest Y with X^Y =< Z. log_up: the least with X^Y >= Z.
log_down(Z, X, Y) :- ( ( Z == sup ; X == 1 ) -> Y = sup ; exponent(X, Z, X, 0, Y) ).
exponent(X, Z, Power, Y0, Y) :- ( Power > Z -> Y = Y0 ; Y1 is Y0+1, P1 is Power*X, exponent(X, Z, P1, Y1, Y) ).
log_up(Z, X, Y) :- ( ( Z =< 1 ; X == sup ) -> Y = 1 ; X == 1 -> Y = sup ; Z1 is Z-1, exponent(X, Z1, X, 0, Y1), Y is Y1+1 ).

% ---- Truth values ----------------------------------------------------

#\ P       :- truth(#\ P).
P #\/ Q    :- truth(P #\/ Q).
P #/\ Q    :- truth(P #/\ Q).
P #\ Q     :- truth(P #\ Q).
P #<==> Q  :- truth(P #<==> Q).
P #==> Q   :- truth(P #==> Q).
P #<== Q   :- truth(Q #==> P).
truth(F) :- ( queued(F) -> true ; propagation(( formula(F), holds(F) )) ).


connective(P #\/ Q, or, P, Q).
connective(P #/\ Q, and, P, Q).
connective(P #\ Q, differ, P, Q).
connective(P #<==> Q, same, P, Q).
connective(P #==> Q, implies, P, Q).
connective(P #<== Q, implied, P, Q).
is_relation(_ #= _).
is_relation(_ #\= _).
is_relation(_ #< _).
is_relation(_ #> _).
is_relation(_ #=< _).
is_relation(_ #>= _).

% formula(+F): F is well formed, and its variables have their type.
formula(F) :-
    (   var(F) -> variable_of(F), narrow(F, [0-1])
    ;   ( F == 0 ; F == 1 ) -> true
    ;   ( F = #(X) ; F = ?(X) ) -> wrapper(F, X), ( var(X) -> narrow(X, [0-1]) ; formula(X) )
    ;   F = (#\ P) -> formula(P)
    ;   connective(F, _, P, Q) -> formula(P), formula(Q)
    ;   F = (X in Range) -> range_to_fdset(Range, _), narrow(X, [inf-sup])
    ;   F = (X in_set Set) -> is_fdset(Set), narrow(X, [inf-sup])
    ;   is_relation(F)
    ->  arg(1, F, A), arg(2, F, B), terms(A, 1, 0, _, _, [], set(_)), terms(B, 1, 0, _, _, [], set(_)),
        term_variables(F, Xs), narrow_all(Xs, [inf-sup])
    ;   domain_error(clpfd_reifiable_expression, F)
    ).

% reduced(+F, -G): what is left of F by the present domains, 0 or 1 if it is decided.
reduced(F, G) :-
    (   var(F) -> ( fixed(F, V) -> G = V ; G = F )
    ;   integer(F) -> G = F
    ;   ( F = #(X) ; F = ?(X) ) -> reduced(X, G)
    ;   F = (#\ P) -> reduced(P, P1), complement(P1, G)
    ;   connective(F, Op, P, Q) -> reduced(P, P1), reduced(Q, Q1), combined(Op, P1, Q1, G1), one_set(G1, G)
    ;   F = (X in Range) -> range_to_fdset(Range, Set), membership(X, Set, F, G)
    ;   F = (X in_set Set) -> membership(X, Set, F, G)
    ;   verdict(F, T, _), ( var(T) -> G = F ; G = T )
    ).
membership(X, Set, F, G) :-
    fd_set(X, Known), set_intersection(Known, Set, Common),
    ( Common == [] -> G = 0 ; Common == Known -> G = 1 ; G = F ).

complement(P, Q) :-
    ( var(P) -> Q = (#\ P) ; P == 0 -> Q = 1 ; P == 1 -> Q = 0 ; P = (#\ R) -> Q = R ; Q = (#\ P) ).
combined(or, P, Q, R) :- ( ( P == 1 ; Q == 1 ) -> R = 1 ; P == 0 -> R = Q ; ( Q == 0 ; P == Q ) -> R = P ; R = (P #\/ Q) ).
combined(and, P, Q, R) :- ( ( P == 0 ; Q == 0 ) -> R = 0 ; P == 1 -> R = Q ; ( Q == 1 ; P == Q ) -> R = P ; R = (P #/\ Q) ).
combined(same, P, Q, R) :-
    (   P == Q -> R = 1 ; P == 1 -> R = Q ; Q == 1 -> R = P
    ;   P == 0 -> complement(Q, R) ; Q == 0 -> complement(P, R) ; R = (P #<==> Q) ).
combined(differ, P, Q, R) :-
    (   P == Q -> R = 0 ; P == 0 -> R = Q ; Q == 0 -> R = P
    ;   P == 1 -> complement(Q, R) ; Q == 1 -> complement(P, R) ; R = (P #\ Q) ).
combined(implies, P, Q, R) :-
    ( ( P == 0 ; Q == 1 ; P == Q ) -> R = 1 ; P == 1 -> R = Q ; Q == 0 -> complement(P, R) ; R = (P #==> Q) ).
combined(implied, P, Q, R) :-
    ( ( Q == 0 ; P == 1 ; P == Q ) -> R = 1 ; Q == 1 -> R = P ; P == 0 -> complement(Q, R) ; R = (P #<== Q) ).

% A formula over one variable is a set.
one_set(F, G) :-
    (   nonvar(F), connective(F, _, _, _), term_variables(F, [X]), true_set(F, X, Set)
    ->  fdset_to_range(Set, Range), membership(X, Set, X in Range, G)
    ;   G = F
    ).
true_set(F, X, Set) :-
    (   var(F) -> Set = [1-1]
    ;   F = (#\ P) -> true_set(P, X, S), set_complement(S, Set)
    ;   connective(F, Op, P, Q) -> true_set(P, X, S), true_set(Q, X, T), combined_sets(Op, S, T, Set)
    ;   F = (_ in Range) -> range_to_fdset(Range, Set)
    ;   F = (_ in_set Set) -> true
    ;   F =.. [Rel, A, B], linear_terms(A, 1, 0, K0, Ts, Us), linear_terms(B, -1, K0, K, Us, []),
        merged(Ts, [C*_]), solved(Rel, C, K, Set)
    ).
combined_sets(or, S, T, U) :- set_union(S, T, U).
combined_sets(and, S, T, U) :- set_intersection(S, T, U).
combined_sets(implies, S, T, U) :- set_complement(S, N), set_union(N, T, U).
combined_sets(implied, S, T, U) :- combined_sets(implies, T, S, U).
combined_sets(same, S, T, U) :- combined_sets(implies, S, T, V), combined_sets(implies, T, S, W), set_intersection(V, W, U).
combined_sets(differ, S, T, U) :- combined_sets(same, S, T, V), set_complement(V, U).
linear_terms(E, F, K0, K, Ts, Us) :- reducible(E, 400), terms(E, F, K0, K, Ts, Us, set(_)).
% solved(+Rel, +A, +K, -Set): the X with A*X + K Rel 0.
solved(#=, A, K, Set) :- ( K mod A =:= 0 -> V is -K // A, Set = [V-V] ; Set = [] ).
solved(#\=, A, K, Set) :- solved(#=, A, K, S), set_complement(S, Set).
solved(#=<, A, K, Set) :- ( A > 0 -> H is -K div A, Set = [inf-H] ; L is -(-K div -A), Set = [L-sup] ).
solved(#<, A, K, Set) :- K1 is K+1, solved(#=<, A, K1, Set).
solved(#>=, A, K, Set) :- B is -A, K1 is -K, solved(#=<, B, K1, Set).
solved(#>, A, K, Set) :- B is -A, K1 is 1-K, solved(#=<, B, K1, Set).

% verdict(+Relation, -T, ?Doubt): T is 1 or 0 if Relation is decided. It is
% false where one of its operations is not defined, and Doubt is maybe if
% there are such places.
verdict(Goal, T, Doubt) :-
    Goal =.. [Rel, A, B],
    ( simple(A), simple(B) -> simple_verdict(Rel, A, B, T) ; general_verdict(Rel, A, B, T, Doubt) ).
simple_verdict(#=, A, B, T) :-
    (   A == B -> T = 1
    ;   fd_set(A, S), fd_set(B, U), S = [L-H|_], U = [M-I|_],
        ( L == H, M == I, S = [_], U = [_] -> ( L =:= M -> T = 1 ; T = 0 ) ; set_intersect(S, U) -> true ; T = 0 )
    ).
simple_verdict(#\=, A, B, T) :- simple_verdict(#=, A, B, U), opposite_truth(U, T).
simple_verdict(#<, A, B, T) :-
    ( A == B -> T = 0 ; fd_inf(A, L), fd_sup(B, I), \+ fdset:before(L, I) -> T = 0 ; fd_sup(A, H), fd_inf(B, M), fdset:before(H, M) -> T = 1 ; true ).
simple_verdict(#>, A, B, T) :- simple_verdict(#<, B, A, T).
simple_verdict(#>=, A, B, T) :- simple_verdict(#<, A, B, U), opposite_truth(U, T).
simple_verdict(#=<, A, B, T) :- simple_verdict(#<, B, A, U), opposite_truth(U, T).
general_verdict(Rel, A, B, T, Doubt) :-
    terms(A, 1, 0, K0, Ts, Us, set(Doubt)), terms(B, -1, K0, K, Us, [], set(Doubt)),
    merged(Ts, Terms),
    ( without_value(Terms) -> T = 0 ; decide(Rel, K, Terms, T0), ( T0 == 1, Doubt == maybe -> true ; T = T0 ) ).
without_value([_*X|Ts]) :- ( X == [] -> true ; without_value(Ts) ).
decide(#=, K, Ts, T) :- equal_to_zero(Ts, K, T).
decide(#\=, K, Ts, T) :- equal_to_zero(Ts, K, U), opposite_truth(U, T).
decide(#=<, K, Ts, T) :- up_to_zero(Ts, K, T).
decide(#<, K, Ts, T) :- K1 is K+1, up_to_zero(Ts, K1, T).
decide(#>, K, Ts, T) :- up_to_zero(Ts, K, U), opposite_truth(U, T).
decide(#>=, K, Ts, T) :- K1 is K+1, up_to_zero(Ts, K1, U), opposite_truth(U, T).
opposite_truth(U, T) :- ( var(U) -> true ; T is 1-U ).
up_to_zero(Ts, K, T) :-
    sum_range(Ts, K, K, Low, High),
    ( integer(High), High =< 0 -> T = 1 ; integer(Low), Low > 0 -> T = 0 ; true ).
equal_to_zero(Ts, K, T) :-
    sum_range(Ts, K, K, Low, High),
    (   ( integer(Low), Low > 0 ; integer(High), High < 0 ) -> T = 0
    ;   Low == High -> T = 1
    ;   Ts = [A*X] -> ( K mod A =:= 0, V is -K // A, value_set(X, S), fdset:has_element(S, V) -> true ; T = 0 )
    ;   Ts = [A*X, B*Y], abs(A) =:= abs(B)
    ->  (   K mod A =:= 0, value_set(X, S), value_set(Y, U), F is -A // B, C is -K // B,
            fdset:affine(S, F, C, V), set_intersect(V, U) -> true
        ;   T = 0 )
    ;   common_divisor(Ts, 0, D), K mod D =\= 0 -> T = 0
    ;   true
    ).
common_divisor([], G, G).
common_divisor([A*_|Ts], G, D) :- H is gcd(A, G), ( H =:= 1 -> D = H ; common_divisor(Ts, H, D) ).
% The variables of a sum and the sets of its operations.
value_set(X, Set) :- ( var(X) -> fd_set(X, Set) ; Set = X ).
sum_range([], Low, High, Low, High).
sum_range([A*X|Ts], Low0, High0, Low, High) :-
    value_set(X, Set), Set = [L-_|_], set_max(Set, H),
    ( A > 0 -> times(A, L, L1), times(A, H, H1) ; times(A, H, L1), times(A, L, H1) ),
    add(Low0, L1, Low1), add(High0, H1, High1), sum_range(Ts, Low1, High1, Low, High).
set_of(E, X, Doubt, Set) :-
    (   value_of(E, X) -> fd_set(X, Set)
    ;   terms(E, 1, 0, K, Ts, [], set(Doubt)), merged(Ts, Terms), sum_set(Terms, K, Set)
    ).
sum_set(Terms, K, Set) :-
    (   without_value(Terms) -> Set = []
    ;   Terms = [A*X], abs(A) =:= 1 -> value_set(X, S), fdset:affine(S, A, K, Set)
    ;   sum_range(Terms, K, K, Low, High), Set = [Low-High]
    ).

% holds(+F): F is true. What is not decided waits. A part of F is reduced
% anew when another one may have narrowed its domains.
holds(F) :- reduced(F, G), hold(G).
hold(F) :-
    (   var(F) -> narrow(F, [1-1])
    ;   integer(F) -> F =:= 1
    ;   F = (#\ P) -> deny(P)
    ;   F = (P #/\ Q) -> hold(P), holds(Q)
    ;   F = (P #<==> Q), var(P), var(Q) -> after(P = Q)
    ;   F = (X in Range) -> range_to_fdset(Range, Set), narrow(X, Set)
    ;   F = (X in_set Set) -> narrow(X, Set)
    ;   is_relation(F) -> read_relation(F)
    ;   wait_formula(F)
    ).
deny(F) :-
    (   var(F) -> narrow(F, [0-0])
    ;   integer(F) -> F =:= 0
    ;   F = (#\ P) -> hold(P)
    ;   F = (P #\/ Q) -> deny(P), holds(#\ Q)
    ;   F = (P #==> Q) -> hold(P), holds(#\ Q)
    ;   F = (P #<== Q) -> deny(P), holds(Q)
    ;   F = (P #<==> Q) -> hold(P #\ Q)
    ;   F = (P #\ Q) -> hold(P #<==> Q)
    ;   F = (X in Range) -> range_to_fdset(Range, S), set_complement(S, Set), narrow(X, Set)
    ;   F = (X in_set S) -> set_complement(S, Set), narrow(X, Set)
    ;   is_relation(F), verdict(F, T, Doubt), T \== 1, Doubt \== maybe
    ->  ( T == 0 -> true ; contrary(F, G), read_relation(G) )
    ;   wait_formula(#\ F)
    ).
contrary(A #= B, A #\= B).
contrary(A #\= B, A #= B).
contrary(A #< B, A #>= B).
contrary(A #>= B, A #< B).
contrary(A #> B, A #=< B).
contrary(A #=< B, A #> B).
wait_formula(F) :- term_variables(F, Vars), waiting_operation(F, Form), wait(Form, Vars).

% ---- Distinct values -------------------------------------------------

% Distinct representatives. Both strengths remove assigned values.
% For n remaining places, a domain of size >= n can occur in neither a
% shortage nor a tight set blocking a different place. Only short rows
% need enumeration. The shared matching service also returns the values
% occupied in every matching of those rows.
all_distinct(Xs) :- ( queued(all_distinct(Xs)) -> true ; must_be(list, Xs), propagation(distinct(Xs, all_distinct(Xs))) ).
all_different(Xs) :- ( queued(all_different(Xs)) -> true ; must_be(list, Xs), propagation(distinct(Xs, all_different(Xs))) ).
distinct(Xs, Goal) :-
    places(Xs, Open, Fixed),
    sort(Fixed, Unique), length(Unique, Count), length(Fixed, Count),
    term_variables(Open, Vars), length(Vars, Places), length(Open, Places),
    (   Open == [] -> true
    ;   fdset:of_sorted(Unique, Taken),
        ( Goal = all_different(_) -> N = 0 ; N = Places ),
        partition_domains(Open, N, Taken, Short, Menus, Wide),
        '$distinct_domains'(Menus, Supports, Held),
        list_to_fdset(Held, Reserved),
        wait(Goal, Open),
        narrow_short(Short, Supports), narrow_wide(Wide, Reserved)
    ).
places([], [], []).
places([X|Xs], Open, Fixed) :-
    (   nonvar(X) -> must_be(integer, X), Fixed = [X|More], Open = Rest
    ;   fixed(X, Value) -> Fixed = [Value|More], Open = Rest
    ;   ( fd_var(X) -> true ; narrow(X, [inf-sup]) ), Open = [X|Rest], Fixed = More
    ),
    places(Xs, Rest, More).
partition_domains([], _, _, [], [], []).
partition_domains([X|Xs], N, Taken, Short, Menus, Wide) :-
    fd_set(X, Before), set_subtract(Before, Taken, Left),
    \+ empty_fdset(Left), set_size(Left, Size),
    (   integer(Size), Size < N
    ->  set_to_list(Left, Values), Short = [X|Rest], Menus = [Values|More], Wide = Others
    ;   Short = Rest, Menus = More, Wide = [row(X, Left, Size)|Others]
    ),
    partition_domains(Xs, N, Taken, Rest, More, Others).
narrow_short([], []).
narrow_short([X|Xs], [Values|Vs]) :- values_set(Values, Set), narrow(X, Set), narrow_short(Xs, Vs).
narrow_wide([], _).
narrow_wide([row(X, Left, Size)|Rows], Reserved) :-
    % Like SWI, wait for a finite domain before applying Hall exclusions.
    ( Size == sup -> Set = Left ; set_subtract(Left, Reserved, Set) ),
    narrow(X, Set), narrow_wide(Rows, Reserved).

% ---- Sums, chains and orders -----------------------------------------

sum(Xs, Rel, Expr) :- must_be(list, Xs), ones(Xs, Cs), scalar_product(Cs, Xs, Rel, Expr).
ones([], []).
ones([_|Xs], [1|Cs]) :- ones(Xs, Cs).
% The sum of numbers is computed if no relation is given.
scalar_product(Cs, Xs, Rel, Expr) :-
    (   queued(scalar_product(Cs, Xs, Rel, Expr)) -> true
    ;   must_be(list(integer), Cs), must_be(list, Xs), integers(Xs),
        ( var(Rel), ground(Xs), simple(Expr) -> Rel = (#=) ; must_be(callable, Rel) ),
        ( mirrored(Rel, _) -> true ; domain_error(scalar_product_relation, Rel) ),
        propagation(product_relation(Cs, Xs, Rel, Expr))
    ).
product_relation(Cs, Xs, Rel, Expr) :-
    products(Cs, Xs, 0, K0, Ts, Us), terms(Expr, -1, K0, K, Us, [], post),
    term_variables(Xs-Expr, Vars), merged(Ts, Terms), compare_sum(Rel, K, Terms, _), narrow_all(Vars, [inf-sup]).
products([], [], K, K, Us, Us).
products([C|Cs], [X|Xs], K0, K, Ts, Us) :-
    (   var(X) -> Ts = [C*X|Vs], products(Cs, Xs, K0, K, Vs, Us)
    ;   must_be(integer, X), K1 is K0+C*X, products(Cs, Xs, K1, K, Ts, Us)
    ).

chain(Xs, Rel) :-
    must_be(list, Xs), integers(Xs),
    ( ground(Rel) -> true ; instantiation_error(Rel) ),
    ( mirrored(Rel, _), Rel \== (#\=) -> true ; domain_error(chain_relation, Rel) ),
    propagation(in_relation(Xs, Rel)).
in_relation([], _).
in_relation([X|Xs], Rel) :- ( Xs = [Y|_] -> related(Rel, X, Y), in_relation(Xs, Rel) ; true ).
integers([]).
integers([X|Xs]) :- ( var(X) -> true ; must_be(integer, X) ), integers(Xs).
% related(+Rel, +X, +Y): the relation between variables of a constraint.
related(Rel, X, Y) :-
    narrow_all([X, Y], [inf-sup]), ( Rel == (#=) -> same(X, Y) ; Goal =.. [Rel, X, Y], relation(Goal) ).

lex_chain(Lists) :-
    (   queued(lex_chain(Lists)) -> true
    ;   must_be(list(list), Lists), all_integers(Lists), propagation(in_order(Lists))
    ).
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
    ;   narrow_all([X, Y], [inf-sup]), term_variables([X, Y, Xs, Ys], Vars), wait(lex_chain([[X|Xs], [Y|Ys]]), Vars),
        fd_inf(X, L), fd_sup(Y, H), narrow(X, [inf-H]), narrow(Y, [L-sup])
    ).
possibly_not_after([], []).
possibly_not_after([X|Xs], [Y|Ys]) :-
    (   X == Y -> possibly_not_after(Xs, Ys)
    ;   fd_inf(X, L), fd_sup(Y, H), ( L == H -> possibly_not_after(Xs, Ys) ; fdset:before(L, H) )
    ).

% Order is <, = or > as X is less than, equal to or greater than Y.
zcompare(Order, X, Y) :-
    (   queued(zcompare(Order, X, Y)) -> true
    ;   ( var(Order) -> true ; order_relation(Order, _) -> true ),
        propagation(( narrow_all([X, Y], [inf-sup]), compared(Order, X, Y) ))
    ).
compared(Order, X, Y) :-
    (   nonvar(Order) -> order_relation(Order, Rel), related(Rel, X, Y)
    ;   possible_orders(X, Y, [Known]) -> after(Order = Known)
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
    (   queued(element(N, Xs, X)) -> true
    ;   must_be(list, Xs), integers([N]), Xs = [_|_], length(Xs, Length),
        propagation(( narrow(N, [1-Length]), narrow_all(Xs, [inf-sup]), narrow(X, [inf-sup]), chosen(N, Xs, X) ))
    ).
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

% Every tuple is a row of the relation. What waits is the part of the table
% that still fits. If a pass drops no row, each value has kept its support.
tuples_in(Tuples, Relation) :-
    (   queued(tuples_in(Tuples, Relation)) -> true
    ;   must_be(list(list), Tuples), all_integers(Tuples), must_be(list(list(integer)), Relation),
        propagation(in_relation_each(Tuples, Relation))
    ).
in_relation_each([], _).
in_relation_each([Tuple|Tuples], Rows) :-
    narrow_all(Tuple, [inf-sup]), row(Tuple, Rows, posted), in_relation_each(Tuples, Rows).
row(Tuple, Rows, State) :-
    copy_term_nat(Tuple, Pattern), sets(Tuple, Sets), fitting(Rows, Pattern, Sets, Fit),
    Fit = [First|_],
    (   State == woken, same_length(Rows, Fit) -> true
    ;   columns(First, Fit, Columns), narrow_columns(Tuple, Columns)
    ),
    term_variables(Tuple, Vars), open_ones(Vars, Open),
    ( Open = [_,_|_] -> wait(tuples_in([Tuple], Fit), Open) ; true ).
sets([], []).
sets([X|Xs], [S|Ss]) :- fd_set(X, S), sets(Xs, Ss).
fitting([], _, _, []).
fitting([Row|Rows], Pattern, Sets, Fit) :-
    ( \+ Pattern \= Row, members(Row, Sets) -> Fit = [Row|Rest] ; Fit = Rest ), fitting(Rows, Pattern, Sets, Rest).
members([], []).
members([V|Vs], [S|Ss]) :- fdset:has_element(S, V), members(Vs, Ss).
narrow_columns([], []).
narrow_columns([X|Xs], [Values|Columns]) :- values_set(Values, Set), narrow(X, Set), narrow_columns(Xs, Columns).

% An automaton is a chain of tables. A variable between two of them is the
% state. With counters each row also has the number of its expressions.
automaton(Xs, Nodes, Arcs) :- automaton(Xs, _, Xs, Nodes, Arcs, [], [], _).
automaton(Sequence, Template, Signature, Nodes, Arcs, Counters, Initials, Finals) :-
    must_be(list(list), [Signature, Nodes, Arcs, Counters, Initials]),
    node_names(Nodes, Named, Others), arc_names(Arcs, Others), sort(Named, States), ends(Nodes, States, Sources, Sinks),
    integers(Signature), integers(Initials), updates(Arcs, Counters, [], Updates), rows(Arcs, States, Counters, Updates, Rows),
    same_length(Counters, Initials), same_length(Counters, Finals),
    propagation(( narrow_all(Signature, [inf-sup]), narrow_all(Initials, [inf-sup]), narrow_all(Finals, [inf-sup]),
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
    narrow_all([Next|Later], [inf-sup]),
    (   Names == [] -> row([Start, X, Next], Rows, posted)
    ;   row([Start, X, Next, Update], Rows, posted), next_counters(Machine, Item, Counters, Update, Later)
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
    ;   term_variables(E, Vars), narrow_all([V|Vars], [inf-sup]),
        ( total(E) -> read_relation(V #= E) ; truth(Update #= I #==> V #= E) )
    ),
    evaluated(Es, I, Update, Vs).
total(E) :-
    (   simple(E) -> true
    ;   ( linear_form(E) ; operation(E, Op, _, B), ( memberchk(Op, [*, min, max, abs, /\, \/, xor]) ; divides(Op), simple(B), nonzero(B) ) )
    ->  E =.. [_|Es], all_total(Es)
    ).
nonzero(X) :- fd_set(X, Set), \+ fdset:has_element(Set, 0).
all_total([]).
all_total([E|Es]) :- total(E), all_total(Es).

same_all([], []).
all_same([], []).
all_same([X|Xs], [Y|Ys]) :- same(X, Y), all_same(Xs, Ys).

% ---- Occurrences -----------------------------------------------------

% Every variable has one of the keys, and each key occurs as often as its number says.
global_cardinality(Xs, Pairs) :- global_cardinality(Xs, Pairs, []).
global_cardinality(Xs, Pairs, Options) :-
    (   queued(global_cardinality(Xs, Pairs, Options)) -> true
    ;   must_be(list(list), [Xs, Pairs, Options]), integers(Xs), keys_numbers(Pairs, Keys, Numbers),
        sort(Keys, Different), ( same_length(Keys, Different) -> true ; domain_error(gcc_unique_key_pairs, Pairs) ),
        length(Xs, Length), values_set(Keys, Set),
        propagation(( costs(Options, Xs, Keys), narrow_all(Xs, Set), narrow_all(Numbers, [0-Length]),
                      ( memberchk(consistency(value), Options) -> Form = [consistency(value)] ; Form = [] ),
                      occurrences(Xs, Pairs, Form) ))
    ).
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
    narrow_all([X, C], [inf-sup]), key_costs(Keys, Row, Table), row([X, C], Table, posted), cost_rows(Xs, Rows, Keys, Cs).
key_costs(Keys, Costs, Table) :- ( Keys = [K|Ks], Costs = [C|Cs] -> Table = [[K, C]|Rest], key_costs(Ks, Cs, Rest) ; Table = [] ).
related_sum(Xs, Sum) :- narrow(Sum, [inf-sup]), ones(Xs, Cs), product_relation(Cs, Xs, #=, Sum).

% All steps see the same state of the variables. What they change wakes the
% constraint again.
occurrences(Xs, Pairs, Options) :-
    form(Options, Xs, Pairs, Goal), term_variables(Xs-Pairs, Vars), wait(Goal, Vars),
    known_and_open(Xs, Values, Open), counted(Pairs, Values, Open, Ns, Bounds), length(Xs, Length), K is -Length,
    ( Options == [] -> More = [at_most_so_often(Open, Bounds), at_least_so_often(Open, Bounds)] ; More = [] ),
    in_turn([sum_of_numbers(Ns, K), needed(Bounds, Open)|More]).
sum_of_numbers(Ns, K) :- merged(Ns, Terms), narrow_sum(#=, K, Terms).
known_and_open([], [], []).
known_and_open([X|Xs], Values, Open) :-
    (   fixed(X, V) -> Values = [V|Vs], known_and_open(Xs, Vs, Open)
    ;   fd_set(X, Set), Open = [X-Set|Rest], known_and_open(Xs, Values, Rest)
    ).
form([], Xs, Pairs, global_cardinality(Xs, Pairs)).
form([O|Os], Xs, Pairs, global_cardinality(Xs, Pairs, [O|Os])).
% counted(+Pairs, +Values, +Open, -Terms, -Bounds): Bounds has key(K, N, Assigned, Possible) for each key.
counted([], _, _, [], []).
counted([K-N|Pairs], Values, Open, [1*N|Ts], [key(K, N, Assigned, Possible)|Keys]) :-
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
    (   queued(circuit(Xs)) -> true
    ;   must_be(list, Xs), integers(Xs), length(Xs, Length),
        propagation(( narrow_nodes(Xs, 1, Length), one_circuit(Xs) ))
    ).
narrow_nodes([], _, _).
narrow_nodes([X|Xs], I, Length) :-
    narrow(X, [1-Length]), ( Length > 1 -> except(X, I) ; true ), I1 is I+1, narrow_nodes(Xs, I1, Length).
one_circuit(Xs) :-
    distinct(Xs, circuit(Xs)), length(Xs, Length), Nodes =.. [nodes|Xs],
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
    (   queued(serialized(Starts, Durations)) -> true
    ;   must_be(list(integer), Durations), same_length(Starts, Durations), integers(Starts), \+ ( member(D, Durations), D < 0 ),
        propagation(( narrow_all(Starts, [inf-sup]), all_apart(Starts, Durations) ))
    ).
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
    (   queued(cumulative(Tasks, Options)) -> true
    ;   must_be(list(list), [Tasks, Options]), resource_limit(Options, Limit),
        propagation(tasks(Tasks, Vars, Shares)), finite_all(Vars),
        ( Tasks == [] -> true ; Limit >= 0, scheduled(Tasks, Shares, Limit) )
    ).
resource_limit(Options, Limit) :-
    (   Options == [] -> Limit = 1
    ;   Options = [limit(L)] -> must_be(integer, L), Limit = L
    ;   domain_error(cumulative_options_empty_or_limit, Options)
    ).
tasks([], [], []).
tasks([Task|Tasks], [S, E|Vars], [Share|Shares]) :-
    ( var(Task) -> instantiation_error(Task) ; Task = task(S, D, E, C, _) ),
    narrow_all([S, E], [inf-sup]), narrow(D, [1-sup]), narrow(C, [0-sup]),
    merged([1*S, 1*D, -1*E], Terms), compare_sum(#=, 0, Terms, _),
    ( ( fixed(D, _) ; fixed(C, _) ) -> Share = none ; operate(*, D, C, #=, Share) ), tasks(Tasks, Vars, Shares).
% What waits can also be called when the domains are not known yet.
scheduled(Tasks, Shares, Limit) :-
    ( queued(scheduled(Tasks, Shares, Limit)) -> true ; propagation(within_limit(Tasks, Shares, Limit)) ).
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
    ( Vars == [] -> true ; K is -Limit, merged(Terms, Ts), narrow_sum(#=<, K, Ts) ), together(Segments, Tasks, Limit).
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
    K is -Limit*(End-Start), term_variables(Terms, Vars), ( Vars == [] -> true ; merged(Terms, Ts), narrow_sum(#=<, K, Ts) ).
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
    (   queued(disjoint2(Rectangles)) -> true
    ;   must_be(list, Rectangles), no_unknown(Rectangles), propagation(all_disjoint(Rectangles))
    ).
no_unknown([]).
no_unknown([X|Xs]) :- ( var(X) -> instantiation_error(X) ; true ), no_unknown(Xs).
all_disjoint([]).
all_disjoint([R|Rs]) :- each_disjoint(Rs, R), all_disjoint(Rs).
each_disjoint([], _).
each_disjoint([Q|Qs], R) :- disjoint_pair(R, Q), each_disjoint(Qs, R).
disjoint_pair(R, Q) :-
    R =.. [_, X, W, Y, H], Q =.. [_, X1, W1, Y1, H1], narrow_all([X, W, Y, H, X1, W1, Y1, H1], [inf-sup]),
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
    verdict(Way, T, _), I1 is I+1,
    ( T == 1 -> Possible = entailed ; apart_ways(Ways, I1, Rest), ( Rest == entailed -> Possible = entailed ; T == 0 -> Possible = Rest ; Possible = [I-Way|Rest] ) ).
apart_ranges(X, W, Y, V) :- fd_inf(W, D), fd_inf(V, E), gap(X, D, E, Gap1), gap(Y, E, D, Gap2), narrow(Y, Gap1), narrow(X, Gap2).
overlap_implies_apart(X, W, X1, W1, Y, H, Y1, H1) :-
    Apart = (Y+H #=< Y1 #\/ Y1+H1 #=< Y),
    truth(X #=< X1 #/\ X1 #< X+W #==> Apart), truth(X1 #=< X #/\ X #< X1+W1 #==> Apart).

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
    ( queued(attached(X, Prop)) -> true ; Prop = propagator(_, state(Dead, _)), Dead == dead -> true ; attach(X, Prop), trigger_once(Prop) ).
trigger_once(propagator(Constraint, State)) :- ( State = state(Dead, _), Dead == dead -> true ; run_propagator(Constraint, State) ).
% Nothing is left of a dead propagator: what waits wakes for the last time.
kill(state(dead, Attached)) :- released(Attached).
released(Attached) :- ( var(Attached) -> true ; Attached = [X|Rest], ( var(X) -> '$notify'(X, clpfd) ; true ), released(Rest) ).

% ---- Enumeration -----------------------------------------------------

indomain(X) :- label([X]).
label(Xs) :- labeling([], Xs).
labeling(Options, Xs) :-
    must_be(list, Options), must_be(list, Xs), finite_all(Xs),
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
    (   selected(Select, Xs, X, Rest)
    ->  (   How == enum -> fd_set(X, Set), value_in(Order, Set, Value), propagation(narrow(X, [Value-Value])), assign(Rest, By)
        ;   How == step
        ->  ( Order == up -> fd_inf(X, Value) ; fd_sup(X, Value) ),
            ( propagation(narrow(X, [Value-Value])), assign(Rest, By) ; propagation(except(X, Value)), assign(Xs, By) )
        ;   fd_inf(X, Low), fd_sup(X, High), Mid is (Low+High) div 2, half(Order, X, Mid), assign(Xs, By)
        )
    ;   true
    ).
value_in(up, Set, X) :- fdset:element_of(Set, X).
value_in(down, Set, X) :- fdset:descending(Set, X).
half(up, X, Mid) :- ( X #=< Mid ; X #> Mid ).
half(down, X, Mid) :- ( X #> Mid ; X #=< Mid ).

% selected(+Select, +Xs, -X, -Rest): the next variable. It fails if there is none.
selected(leftmost, [X0|Xs], X, Rest) :- !,
    ( integer(X0) -> selected(leftmost, Xs, X, Rest) ; X = X0, Rest = Xs ).
selected(Select, Xs, X, Rest) :-
    unassigned(Xs, Ys), Ys = [Y|Zs], ranking(Select, Y, Rank), best(Zs, Select, Y, Rank, X), without(Ys, X, Rest).
unassigned([], []).
unassigned([X|Xs], Ys) :- ( integer(X) -> Ys = Zs ; Ys = [X|Zs] ), unassigned(Xs, Zs).
best([], _, X, _, X).
best([Y|Ys], Select, X0, Rank0, X) :-
    ranking(Select, Y, Rank), ( Rank @< Rank0 -> best(Ys, Select, Y, Rank, X) ; best(Ys, Select, X0, Rank0, X) ).
without([Y|Ys], X, Rest) :- ( Y == X -> Rest = Ys ; Rest = [Y|Zs], without(Ys, X, Zs) ).
ranking(ff, X, Size) :- fd_size(X, Size).
ranking(ffc, X, Size-Rank) :- fd_size(X, Size), fd_degree(X, Degree), Rank is -Degree.
ranking(min, X, Low) :- fd_inf(X, Low).
ranking(max, X, Rank) :- fd_sup(X, High), Rank is -High.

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
