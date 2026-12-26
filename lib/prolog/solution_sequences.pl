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
    Max > 0, counted(Goal, I), ( I >= Max -> ! ; true ).
offset(Skip, Goal) :-
    must_be(integer, Skip),
    ( Skip < 0 -> domain_error(not_less_than_zero, Skip) ; true ),
    counted(Goal, I), I > Skip.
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
 * size_limit(N), and that of the parts in them by node_limit(N). At the limit
 * it forgets all but the last answer. */
reduced(Goal) :- reduced(Goal, Goal, []).
reduced(Pattern, Goal, Options) :-
    option(size_limit(Size), Options, 10000), must_be(integer, Size),
    option(node_limit(Nodes), Options, infinite),
    ( Nodes == infinite -> true ; must_be(integer, Nodes) ),
    empty_nb_set(Set), Seen = seen(Set, 0, 0),
    call(Goal),
    arg(1, Seen, Set1), add_nb_set(Pattern, Set1, true),
    arg(2, Seen, N0), N is N0+1,
    ( Nodes == infinite -> M = 0 ; parts(Pattern, P), arg(3, Seen, M0), M is M0+P ),
    (   ( N >= Size ; Nodes \== infinite, M >= Nodes )
    ->  empty_nb_set(Set2), add_nb_set(Pattern, Set2),
        nb_setarg(1, Seen, Set2), nb_setarg(2, Seen, 1), nb_setarg(3, Seen, 0)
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
      functor(Buffer, items, N),
      chunks(Generator, Item, N, Buffer, count(0), List, Tail)
    ).

% The generator's bindings stay local. Save independent answers in slots
% and return each full chunk immediately, even for an infinite generator.
chunks(Goal, Item, Max, Buffer, Count, List, Tail) :-
    functor(Buffer, items, Max), Count = count(_),
    ( call_cleanup(call(Goal), Last = true),
      arg(1, Count, K), I is K+1, nb_setarg(I, Buffer, Item),
      ( Last == true -> !
      ; I == Max -> nb_setarg(1, Count, 0)
      ; nb_setarg(1, Count, I), fail
      )
    ; arg(1, Count, I)
    ),
    answers(I, Buffer, Tail, List).

answers(0, _, L, L) :- !.
answers(I, Buffer, L, List) :-
    arg(I, Buffer, A), K is I-1, answers(K, Buffer, [A|L], List).
