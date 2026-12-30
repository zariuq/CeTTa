% A selector returns the entire occurrence, including the work on
% its private variables. Neither the first offered tuple nor a bare
% value is a substitute for the tuple that won in this resolution.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.
:- table maybe/0, earliest(+,first), leftmost(+,lattice(left/3)),
         rightmost(+,lattice(right/3)), exclusive(lattice(effect/3)),
         broken_sum(lattice(plus/3)), hidden(+,first), unknown/1, discard/1.

maybe :- tnot(maybe).
unknown(X) :- tnot(unknown(X)).
discard(_).
left(A,_,A).
right(_,B,B).
effect(_,_,_) :- throw(unexpected_join).
earliest(open,pair(X,X)) :- maybe.
earliest(open,backup).
earliest(guarded,box(X)) :- maybe, dif(X,red).
earliest(guarded,box(X)) :- dif(X,blue).
earliest(equal,box(X)) :- maybe, dif(X,red).
earliest(equal,box(X)) :- dif(X,red).
earliest(selected,box(X)) :- maybe, freeze(X,X=red).
earliest(selected,plain).
leftmost(choice,box(X)) :- maybe, dif(X,red).
leftmost(choice,box(X)) :- dif(X,blue).
rightmost(choice,box(X)) :- dif(X,blue).
rightmost(choice,box(X)) :- maybe, dif(X,red).
exclusive(box(X)) :- maybe, dif(X,red).
exclusive(box(X)) :- tnot(maybe), dif(X,blue).
broken_sum(_X) :- maybe.
broken_sum(1).
hidden(a,X) :- unknown(X).
hidden(a,backup).

permitted(G,V,Colors) :- call(G), findall(C,(member(C,[blue,red]),V=C),Colors).
selections(G,V,Choices) :- findall(Cs,permitted(G,V,Cs),Choices).
colored(G,T,C,D) :- call_delays(G,D), T=box(V), member(C,[blue,red]), V=C.
law((earliest(open,Value),Value=pair(A,B),A==B,var(A)),yes,[yes]).
law((findall(S,(earliest(open,V),(V==backup->S=backup;S=pair)),L),
     \+tnot(earliest(open,_))),L,[[pair,backup]]).
law(selections((earliest(guarded,T),T=box(V)),V,L),L,[[[blue],[red]]]).
law(selections((earliest(equal,T),T=box(V)),V,L),L,[[[blue]]]).
law(selections((leftmost(choice,T),T=box(V)),V,L),L,[[[blue],[red]]]).
law(selections((rightmost(choice,T),T=box(V)),V,L),L,[[[red],[blue]]]).
law(selections((exclusive(T),T=box(V)),V,L),L,[[[blue],[red]]]).
law(colored(earliest(guarded,T),T,C,D),C-D,[blue-maybe,red-tnot(maybe)]).
law(colored(earliest(equal,T),T,C,D),C-D,[blue-true]).
law(colored(rightmost(choice,T),T,C,D),C-D,[red-tnot(maybe),blue-maybe]).
law(colored(exclusive(T),T,C,D),C-D,[blue-maybe,red-tnot(maybe)]).
law((earliest(selected,T),T=box(X),garbage_collect,X=red),ok,[ok]).
law((earliest(selected,T),T=box(X),X=blue),ok,[]).
law((earliest(selected,V),V==plain),ok,[ok]).
law(broken_sum(_),ok,raises(permission_error(aggregate,conditional_answers,broken_sum/1))).
law(hidden(a,_),ok,raises(permission_error(aggregate,conditional_answers,hidden/2))).
law((discard(1),discard(2),discard(3),abolish_table_subgoals(discard(_)),
     discard(4),garbage_collect,selections((earliest(guarded,T),T=box(V)),V,L)),L,[[[blue],[red]]]).
law((abolish_table_subgoals(maybe),\+current_table(earliest(guarded,_),_),
     selections((earliest(guarded,T),T=box(V)),V,L)),L,[[[blue],[red]]]).

:- initialization((check_laws(selected_rows),halt)).
