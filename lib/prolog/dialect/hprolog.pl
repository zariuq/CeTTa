/* hProlog compatibility. Identity tests must never bind a variable
 * in a constraint while looking for an occurrence of that variable. */
:- module(hprolog, [memberchk_eq/2, chr_delete/3, list_difference_eq/3, intersect_eq/3,
                    substitute_eq/4, sublist/2, bounded_sublist/3, take/3, drop/3,
                    split_at/4, or_list/2, max_go_list/2, empty_ds/1, get_ds/3,
                    put_ds/4, ds_to_list/2, init_store/2, update_store/2, get_store/2,
                    make_init_store_goal/3, make_update_store_goal/3,
                    make_get_store_goal/3, make_get_store_goal_no_error/3, time/3]).
:- autoload(library(assoc), [empty_assoc/1,get_assoc/3,put_assoc/4,assoc_to_list/2]).
:- meta_predicate time(0,-,-).

memberchk_eq(X,[Y|Ys]) :- ( X == Y -> true ; memberchk_eq(X,Ys) ).

chr_delete(Xs,X,Ys) :- list_difference_eq(Xs,[X],Ys).
list_difference_eq([],_,[]).
list_difference_eq([X|Xs],Test,Result) :-
    ( memberchk_eq(X,Test) -> Result=Rest ; Result=[X|Rest] ),
    list_difference_eq(Xs,Test,Rest).

intersect_eq([],_,[]).
intersect_eq([X|Xs],Test,Result) :-
    ( memberchk_eq(X,Test) -> Result=[X|Rest] ; Result=Rest ),
    intersect_eq(Xs,Test,Rest).

substitute_eq(_,[],_,[]).
substitute_eq(X,[Y|Ys],Z,[V|Vs]) :-
    ( X == Y -> V=Z ; V=Y ), substitute_eq(X,Ys,Z,Vs).

% Enumerate the whole list first, then proper subsequences in order
% of the first omitted occurrence.
sublist(Xs,Xs).
sublist(Part,All) :- omitted(Part,All).
omitted(Part,[_|Tail]) :- sublist(Part,Tail).
omitted([X|Xs],[X|Ys]) :- omitted(Xs,Ys).

bounded_sublist([],_,_).
bounded_sublist([X|Xs],[X|Ys],N) :- N > 0, M is N-1, bounded_sublist(Xs,Ys,M).
bounded_sublist(Xs,[_|Ys],N) :- N > 0, bounded_sublist(Xs,Ys,N).

take(N,Xs,First) :- split_at(N,Xs,First,_).
drop(N,Xs,Rest) :- split_at(N,Xs,_,Rest).
split_at(0,Xs,[],Xs) :- !.
split_at(N,[X|Xs],[X|First],Rest) :- N > 0, M is N-1, split_at(M,Xs,First,Rest).

or_list(Xs,Or) :- bits(Xs,0,Or).
bits([],V,V).
bits([X|Xs],V,Or) :- Next is V \/ X, bits(Xs,Next,Or).
max_go_list([X|Xs],Max) :- largest(Xs,X,Max).
largest([],V,V).
largest([X|Xs],V,Max) :- ( X @> V -> Next=X ; Next=V ), largest(Xs,Next,Max).

empty_ds(Tree) :- empty_assoc(Tree).
get_ds(Key,Tree,Value) :- get_assoc(Key,Tree,Value).
put_ds(Key,Tree,Value,Next) :- put_assoc(Key,Tree,Value,Next).
ds_to_list(Tree,Entries) :- assoc_to_list(Tree,Entries).

init_store(Key,Val) :- nb_setval(Key,Val).
update_store(Key,Val) :- b_setval(Key,Val).
get_store(Key,Val) :- nb_getval(Key,Val).
make_init_store_goal(Key,Val,nb_setval(Key,Val)).
make_update_store_goal(Key,Val,b_setval(Key,Val)).
make_get_store_goal(Key,Val,nb_getval(Key,Val)).
make_get_store_goal_no_error(Key,Val,nb_current(Key,Val)).

time(Goal,CPU,Wall) :-
    statistics(cputime,C0), get_time(W0), call(Goal),
    statistics(cputime,C1), get_time(W1), CPU is C1-C0, Wall is W1-W0.
