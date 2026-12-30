:- module(solution_sequences, [limit/2, offset/2, distinct/1, distinct/2, reduced/1, reduced/3,
                              order_by/2, group_by/4, call_nth/2, findnsols/4, findnsols/5]).
:- autoload(library(nb_set)).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).
:- meta_predicate limit(+,0), offset(+,0), distinct(0), distinct(?,0), reduced(0),
                  reduced(?,0,+), order_by(+,0), group_by(?,?,0,-),
                  call_nth(0,?), findnsols(?,?,0,?), findnsols(?,?,0,?,?).

% Keep only the counter across retries. The generator owns its choices
% and cleanups, including when a consumer cuts away the rest.
counted(Goal, N) :-
    State = count(0), call(Goal),
    arg(1, State, Old), N is Old + 1, nb_setarg(1, State, N).

limit(Max, Goal) :- Max == infinite, !, call(Goal).
limit(Max, Goal) :-
    Max >= 1, counted(Goal, I), ( I+1 > Max -> ! ; true ).
offset(Skip, Goal) :-
    (   Skip > 0 -> counted(Goal, I), I-1 >= Skip
    ;   Skip =:= 0 -> call(Goal)
    ;   domain_error(not_less_than_zero, Skip)
    ).
call_nth(Goal, N) :-
    ( var(N) -> counted(Goal, N)
    ; must_be(integer, N),
      ( N < 1 -> domain_error(not_less_than_one, N) ; true ),
      counted(Goal, I), I == N, !
    ).
distinct(Goal) :- distinct(Goal, Goal).
distinct(Pattern, Goal) :-
    empty_nb_set(Set), call(Goal), add_nb_set(Pattern, Set, true).

/* As distinct/2, but what it remembers is limited: the number of answers by
 * size_limit(N), and that of the parts in them by node_limit(N). Beyond the
 * limit it forgets all but the last answer. */
reduced(Goal) :- reduced(Goal, Goal, []).
reduced(Pattern, Goal, Options) :-
    option(size_limit(Size), Options, 10000),
    option(node_limit(Nodes), Options, infinite),
    empty_nb_set(Set), Seen = seen(Set, 0, 0),
    call(Goal),
    arg(1, Seen, Set1), add_nb_set(Pattern, Set1, true),
    arg(2, Seen, N0), N is N0+1,
    ( Nodes == infinite -> P = 0 ; parts(Pattern, P) ), arg(3, Seen, M0), M is M0+P,
    (   ( N > Size ; Nodes \== infinite, M > Nodes )
    ->  empty_nb_set(Set2), add_nb_set(Pattern, Set2),
        nb_setarg(1, Seen, Set2), nb_setarg(2, Seen, 1), nb_setarg(3, Seen, P)
    ;   nb_setarg(2, Seen, N), nb_setarg(3, Seen, M)
    ).

parts(X, N) :- parts([X], 0, N).
parts([], N, N).
parts([X|Xs], N0, N) :-
    N1 is N0+1,
    ( compound(X) -> compound_name_arguments(X, _, As), parts(As, N1, N2) ; N2 = N1 ),
    parts(Xs, N2, N).

/* order_by(+Orders, :Goal): the answers of Goal by the first of the Orders,
 * asc(Term) or desc(Term), among equal ones by the next, and otherwise as
 * Goal gives them. */
order_by(Orders, Goal) :-
    must_be(list, Orders),
    ( Orders == [] -> domain_error(non_empty_list, Orders) ; true ),
    ordered_terms(Orders, Terms),
    term_variables(Goal, Vars),
    Answer =.. [answer, Vars|Terms],
    findall(Answer, Goal, Answers0),
    reverse(Orders, LeastFirst),
    length(Orders, N), I is N+1,
    in_order(LeastFirst, I, Answers0, Answers),
    member(Answer, Answers).

ordered_terms([], []).
ordered_terms([Order|Orders], [Term|Terms]) :-
    (   var(Order) -> instantiation_error(Order)
    ;   ( Order = asc(Term) ; Order = desc(Term) ) -> true
    ;   domain_error(order_specifier, Order)
    ),
    ordered_terms(Orders, Terms).

in_order([], _, Answers, Answers).
in_order([Order|Orders], I, Answers0, Answers) :-
    ( Order = asc(_) -> By = (@=<) ; By = (@>=) ),
    sort(I, By, Answers0, Answers1),
    J is I-1,
    in_order(Orders, J, Answers1, Answers).

/* group_by(?By, ?Template, :Goal, -Bag): bagof/3 with By as the only free
 * part of Goal. */
group_by(By, Template, Goal, Bag) :-
    term_variables(By, Free),
    term_variables(Goal, Vars),
    others(Vars, Free, Bound),
    bagof(Template, Bound^Goal, Bag).

others([], _, []).
others([V|Vs], Free, Bound) :-
    ( member(F, Free), F == V -> Bound = Bound1 ; Bound = [V|Bound1] ),
    others(Vs, Free, Bound1).

findnsols(N, Template, Goal, List) :- findnsols(N, Template, Goal, List, []).
findnsols(N, Template, Goal, List, Tail) :-
    must_be(integer, N),
    ( N < 0 -> domain_error(not_less_than_zero, N)
    ; N =:= 0 -> List = Tail
    ; copy_term(Template-Goal, Item-Generator),
      chunks(Generator, Item, N, List, Tail)
    ).

% The generator's bindings stay local. Its answers are copied into the places of a term. If a
% chunk has more than that has places, full terms are put aside as lists. A full chunk comes at
% once, even from an infinite generator.
chunks(Goal, Item, Max, List, Tail) :-
    Size is min(Max, 65535), functor(Items, items, Size), Count = count(0),
    Lists is min((Max-1)//Size, 65535), functor(Aside, lists, Lists),
    ( call_cleanup(call(Goal), Last = true),
      arg(1, Count, N0), N is N0+1, Place is N0 mod Size + 1, nb_setarg(Place, Items, Item),
      ( Last == true -> !
      ; N == Max -> nb_setarg(1, Count, 0)
      ; nb_setarg(1, Count, N), Place == Size,
        kept(Size, Items, [], Full), At is N//Size, nb_setarg(At, Aside, Full), fail
      )
    ; arg(1, Count, N)
    ),
    ( N =:= 0 -> List = Tail
    ; Rest is (N-1) mod Size + 1, kept(Rest, Items, Tail, Last1),
      Before is (N-1)//Size, put_before(Before, Aside, Last1, List)
    ).

kept(0, _, L, List) :- !, List = L.
kept(I, Items, L, List) :-
    arg(I, Items, A), K is I-1, kept(K, Items, [A|L], List).
put_before(0, _, L, List) :- !, List = L.
put_before(I, Aside, L, List) :-
    arg(I, Aside, Full), append(Full, L, L1), K is I-1, put_before(K, Aside, L1, List).
