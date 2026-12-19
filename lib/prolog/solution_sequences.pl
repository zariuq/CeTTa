:- module(solution_sequences, [limit/2, offset/2, distinct/1, distinct/2,
                              call_nth/2, findnsols/4, findnsols/5]).
:- use_module(library(nb_set)).
:- meta_predicate limit(?,0), offset(?,0), distinct(0), distinct(?,0),
                  call_nth(0,?), findnsols(?,?,0,?), findnsols(?,?,0,?,?).

% Keep only the counter across retries. The generator owns its choices
% and cleanups, including when a consumer cuts away the rest.
counted(Goal, N) :-
    State = count(0), call(Goal),
    arg(1, State, Old), N is Old + 1, nb_setarg(1, State, N).

limit(infinite, Goal) :- !, call(Goal).
limit(Max, Goal) :-
    Max > 0, counted(Goal, I), ( I >= Max -> ! ; true ).
offset(Skip, Goal) :- counted(Goal, I), I > Skip.
call_nth(Goal, N) :-
    ( var(N) -> counted(Goal, N)
    ; must_be(integer, N),
      ( N < 0 -> throw(error(domain_error(not_less_than_zero,N),_))
      ; N > 0, counted(Goal, I), I == N, !
      )
    ).
distinct(Goal) :- distinct(Goal, Goal).
distinct(Pattern, Goal) :-
    empty_nb_set(Set), call(Goal), add_nb_set(Pattern, Set, true).

findnsols(N, Template, Goal, List) :- findnsols(N, Template, Goal, List, []).
findnsols(N, Template, Goal, List, Tail) :-
    must_be(integer, N),
    ( N < 0 -> throw(error(domain_error(not_less_than_zero,N),_))
    ; N =:= 0 -> List = Tail
    ; copy_term(Template-Goal, Item-Generator),
      functor(Buffer, items, N),
      chunks(Generator, Item, N, Buffer, count(0), List, Tail)
    ).

% The generator's bindings stay local. Save independent answers in slots
% and return each full chunk immediately, even for an infinite generator.
chunks(Goal, Item, Max, Buffer, Count, List, Tail) :-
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
