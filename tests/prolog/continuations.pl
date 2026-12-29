% What is left to do as a term: reset/3 and shift/1.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

s(X) :- shift(ask(X)), X > 0.
two(X, Y) :- shift(a(X)), shift(b(Y)).
alternatives(X) :- member(X, [1, 2, 3]), shift(m), X > 1.
sum(X, Y, Z) :- shift(ask(X)), shift(ask(Y)), Z is X+Y.

% The third argument is 0 if the goal has come to its end.
law(( reset(true, Ball, C) ), Ball-C, [_-0]).
law(( reset(member(X, [1, 2]), _, C) ), X-C, [1-0, 2-0]).
law(reset(fail, _, _), x, []).
law(( reset(s(X), ask(Y), C), C \== 0, Y = 5, call(C) ), X, [5]).
law(( reset(s(_), ask(Y), C), Y = -5, call(C) ), x, []).
law(( reset(two(X, Y), Ball, C), Ball = a(1), reset(C, Ball2, D), Ball2 = b(2), call(D) ), X-Y, [1-2]).
law(( reset(alternatives(X), m, C), call(C) ), X, [2, 3]).
law(( reset(s(X), ask(Y), C), member(Y, [-1, 1, 2]), call(C) ), X, [1, 2]).
law(( reset(sum(X, Y, Z), ask(1), C), reset(C, ask(V), D), member(V, [2, 3]), call(D) ), X+Y=Z, [1+2=3, 1+3=4]).
law(( reset((shift(a) ; true), Ball, C), ( C == 0 -> R = end ; call(C), R = went_on ) ), Ball-R, [a-went_on, _-end]).

% The innermost reset/3 whose ball fits gets it. Those on the way are there again later.
inner(X) :- reset(s(X), other, C), C == 0.
law(( reset(inner(X), ask(Y), C), Y = 3, call(C) ), X, [3]).
between(R) :- reset(( shift(outer), shift(inner(X)) ), inner(1), C), call(C), R = X.
law(( reset(between(R), outer, C), call(C) ), R, [1]).
law(( reset(reset(shift(x(1)), x(A), C), x(B), D) ), A-B-D, [1-_-0]) :- C = _.
law(shift(nobody), x, raises(existence_error(reset, nobody))).
law(reset(shift(z), y, _), x, raises(existence_error(reset, z))).
law(shift(_), x, raises(existence_error(reset, _))).

% Conditions, negation, cuts. The end of a condition takes away what it has left behind.
decided(X) :- decided(_, X).
decided(Y, X) :- ( shift(q(Y)), Y > 1 -> X = yes(Y) ; X = no(Y) ).
soft(X) :- ( member(X, [1, 2]), shift(q(_)) *-> true ; X = none ).
denied(X) :- \+ ( shift(q(Y)), Y > 1 ), X = done.
resumed(G, Ball) :- reset(G, Ball, C), ( C == 0 -> true ; call(C) ).
law(resumed(decided(X), q(5)), X, [yes(5)]).
law(resumed(decided(X), q(0)), X, [no(_)]).
law(resumed(decided(Y,X), q(0)), Y-X, [T-no(T)]).
law(resumed(soft(X), q(_)), X, [1, 2]).
law(resumed(denied(X), q(4)), X, []).
law(resumed(denied(X), q(0)), X, [done]).

% A resumed condition can retire a saved branch. Its storage may
% still be needed, but the last answer already runs the cleanup.
branch(hard,X) :- (shift(q) -> X=a ; X=b).
branch(soft,X) :- (shift(q) *-> X=a ; X=b).
branch(two,X) :- (shift(q) -> (X=a;X=b) ; X=c).
branch(missed,X) :- (shift(q),fail -> X=a ; X=b).
branch(later,X) :- (shift(q),shift(r) -> X=a ; X=b).
branch(kept,X) :- (shift(q),(X=a;X=b) *-> true ; X=c).
branch(earlier,X) :- ((X=a;X=b),shift(q) *-> true ; X=c).
branch(earlier_hard,X) :- ((X=a;X=b),shift(q) -> true ; X=c).
branch(explicit,X) :- (shift(q) -> X=a ; X=b), (true;fail).
branch(moved,X) :- (shift(q) -> X=a ; X=b), garbage_collect.
answer_all(G) :- reset(G,_,C), ( C == 0 -> true ; answer_all(C) ).
after_shift(How,X,Choice) :-
    prolog_current_choice(Before), answer_all(branch(How,X)), prolog_current_choice(After),
    ( Before == After -> Choice=same ; Choice=other ).
observed(How,X,Choice,State) :-
    call_cleanup(after_shift(How,X,Choice), Exit=done),
    ( var(Exit) -> State=open ; State=closed ).
law(observed(hard,X,C,D),X-C-D,[a-same-closed]).
law(observed(soft,X,C,D),X-C-D,[a-same-closed]).
law(observed(two,X,C,D),X-C-D,[a-other-open,b-same-closed]).
law(observed(missed,X,C,D),X-C-D,[b-same-closed]).
law(observed(later,X,C,D),X-C-D,[a-same-closed]).
law(observed(kept,X,C,D),X-C-D,[a-other-open,b-same-closed]).
law(observed(explicit,X,C,D),X-C-D,[a-other-open]).
law(observed(moved,X,C,D),X-C-D,[a-same-closed]).

cut_after(X) :- member(X, [1, 2]), shift(one), !.
cut_after(3).
cut_inside(1) :- ( shift(one), ! ; true ).
cut_inside(2).
law(resumed(cut_after(X), one), X, [1, 2, 3]).
law(resumed(cut_inside(X), one), X, [1, 1, 2]).
later_choice(X) :- shift(one), ( member(X, [1, 2]), ! ; X = 9 ).
later_choice(7).
law(resumed(later_choice(X), one), X, [1, 7]).

% Conditions and cuts with several shift/1 before, in and after them
y(X) :- shift(y(X)).
turns(G, L) :- reset(G, B, C), ( C == 0 -> L = [] ; B = y(X), L = [X|T], turns(C, T) ).
a1 :- ( y(1), y(2) -> y(3) ; y(4) ).
a2 :- ( y(1), y(2) -> ! ; y(4) ).
a3 :- ( y(1) -> ! ; y(4) ), y(5).
a4 :- ( y(1), y(2) -> true ; y(4) ), y(5).
a5 :- y(0), ( y(1), y(2) -> y(3) ; y(4) ).
a6 :- ( y(1), turns(y(2), _), y(3) -> y(5) ; y(4) ).
a7 :- ( y(1), turns(( y(2), y(3) ), _) -> ! ; y(4) ).
b1 :- ( y(1) ; y(2) ), !.
b2 :- ( y(1), y(2) ; y(3) ), !.
b3 :- y(0), ( y(1) ; y(2) ), !.
b4 :- y(0), ( y(1), y(5) ; y(2) ), !.
b5 :- ( y(0), ( y(1) ; y(2) ) ; y(3) ), !.
b6 :- ( y(0), ( y(1), y(5) ; y(2), y(6) ) ; y(3) ), !.
b7 :- ( y(0), ( y(1) ; y(2) ) ; ( y(3) -> y(4) ; y(5) ) ), !.
b8 :- member(X, [1, 2]), y(X), !.
b9 :- ( y(0), ( y(1), y(5) ; y(2), y(6) ) ; ( y(3), y(7) -> y(4) ; y(8) ) ), !.
c1 :- member(X, [1, 2]), ( y(X), y(a) -> y(b) ; y(c) ).
c2 :- ( \+ y(1) ; y(2) ), y(3).
c3 :- ( y(1), fail ; y(2) ), !, y(3).
c4 :- y(1), !, ( y(2) ; y(3) ), y(4).
law(( member(P, [a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4]), findall(L, turns(P, L), Ls) ), P-Ls,
    [a1-[[1, 2, 3]], a2-[[1, 2]], a3-[[1, 5]], a4-[[1, 2, 5]], a5-[[0, 1, 2, 3]], a6-[[1, 3, 5]], a7-[[1]], b1-[[1], [2]], b2-[[1, 2], [3]],
     b3-[[0, 1], [0, 2]], b4-[[0, 1, 5], [0, 2]], b5-[[0, 1], [0, 2], [3]], b6-[[0, 1, 5], [0, 2, 6], [3]], b7-[[0, 1], [0, 2], [3, 4]],
     b8-[[1], [2]], b9-[[0, 1, 5], [0, 2, 6], [3, 7, 4]], c1-[[1, a, b], [2, a, b]], c2-[[2, 3]], c3-[[2, 3]], c4-[[1, 2, 4], [1, 3, 4]]]).

% A handler that goes on with two values, one after the other: so many answers has a goal with it as with a
% predicate that has these two answers. The end of a condition decides about the handler's second value, too,
% whether it has an "else" or alternatives of its own, or not.
values(G) :- reset(G, either(X), C), ( C == 0 -> true ; ( X = 1, values(C) ; X = 2, values(C) ) ).
either(X) :- shift(either(X)).
both(X) :- either(X).
both(X) :- either(X).
decides(1, 1) :- ( either(_) -> ( either(_) -> true ) ).
decides(2, 2) :- either(_), ( either(_) -> true ).
decides(3, 1) :- ( both(_) -> ( either(_) -> true ) ).
decides(4, 1) :- ( both(_), true -> ( either(_) -> true ) ).
decides(5, 1) :- ( true -> ( either(_) -> true ) ).
decides(6, 1) :- ( both(_) -> true ), ( either(_) -> true ).
decides(7, 2) :- ( both(_) -> either(_) ).
decides(8, 4) :- ( either(_) *-> either(_) ; true ).
decides(9, 2) :- ( either(_) *-> ( either(_) -> true ) ; true ).
decides(10, 1) :- ( both(_), either(_) -> true ; true ).
decides(11, 1) :- ( both(_) -> ( both(_) -> true ) ).
decides(12, 1) :- ( member(_, [a, b]), either(_) -> ( member(_, [a, b]), either(_) -> true ) ).
decides(13, 1) :- ( ( either(_) -> either(_) ) -> true ).
decides(14, 1) :- ( ( both(_) -> either(_) ; true ), either(_) -> true ).
decides(15, 1) :- ( either(_) -> ( either(_), either(_) -> true ) ).
decides(16, 1) :- \+ ( ( either(_) -> either(_) ), fail ).
decides(17, 0) :- \+ ( both(_) -> either(_) ).
decides(18, 1) :- ( either(X), X > 1 -> ( either(Y), Y > 1 -> true ) ).
decides(19, 1) :- ( either(X), X > 1 -> ( either(Y), Y > 1 -> true ; fail ) ; true ).
decides(20, 1) :- ( ( either(_) *-> either(_) ; true ) -> ( either(_) -> true ) ).
decides(21, 2) :- ( either(_) -> true ), either(_), ( either(_) -> true ).
decides(23, 1) :- ( ( either(_) -> true ) -> ( either(_) -> true ) ).
decides(25, 1) :- ( ( either(_) -> fail ; true ) ; ( either(_) -> true ) ).
decides(26, 2) :- ( both(_) -> either(_) ), ( either(_) -> true ).
decides(27, 1) :- ( either(_) -> true ), ( either(_) -> true ), ( either(_) -> true ).
law(( clause(decides(I, N), _), findall(x, values(decides(I, _)), L), length(L, M), M =\= N ), I-N-M, []).

% The same with a handler that tries the second value only if the rest fails, under a negation. What has failed
% before leaves nothing behind that the end of the negation could take for its own.
tries(G) :- reset(G, either(X), C), ( C == 0 -> true ; once(( member(X, [3, 1, 2]), tries(C) )) ).
noted(X) :- nb_getval(sum, L), nb_setval(sum, [X|L]).
w1 :- \+ true, atom(a).
w1 :- either(V), noted(V).
w2 :- ( \+ true, atom(a) ; either(V), noted(V) ).
w3 :- fail, atom(a).
w3 :- either(V), noted(V).
w4 :- \+ atom(a), atom(a).
w4 :- either(V), noted(V).
w5 :- ( atom(a) -> fail ; atom(a) ), atom(a).
w5 :- either(V), noted(V).
w6 :- either(V), noted(V).
law(( member(G, [w1, w2, w3, w4, w5, w6]), nb_setval(sum, []), ( tries(\+ G) -> R = yes ; R = no ), nb_getval(sum, L) ), G-R-L,
    [w1-no-[3], w2-no-[3], w3-no-[3], w4-no-[3], w5-no-[3], w6-no-[3]]).
law(( between(1, 200, I), length(Room, I), member(G, [w1, w2, w4]), nb_setval(sum, []), \+ tries(\+ G), nb_getval(sum, L), L \== [3], Room \== [] ), I-G-L, []).

% The end of a condition also takes away what a handler has left for it, but nothing that runs around the
% call: the end of a collection, a cleanup, a handler of errors, a condition that is not decided yet.
% SWI-Prolog, whose continuations are frames, breaks these constructs and is not asked.
has_goals :- reset(s(_), ask(_), C), C = call_continuation([_ > 0]).
law(observed(earlier,X,C,D),X-C-D,[a-other-open,b-same-closed]) :- has_goals.
law(observed(earlier_hard,X,C,D),X-C-D,[a-same-closed]) :- has_goals.
law(( reset(decided(X), q(Y), C), C \== 0, member(Y, [0, 5, 6]), call(C) ), X, [yes(5)]).
law(( reset(decided(X), q(Y), C), C \== 0, findall(X, ( member(Y, [0, 5, 6]), call(C) ), L), length(L, N) ), N-L, [1-[yes(5)]]) :- has_goals.
law(( reset(decided(X), q(5), C), C \== 0, ( \+ call(C) -> R = then(X) ; R = else ) ), R, [else]) :- has_goals.
law(( reset(decided(X), q(5), C), C \== 0, nb_setval(sum, 0), call_cleanup(call(C), nb_setval(sum, clean)), nb_getval(sum, S) ), X-S, [yes(5)-clean]) :- has_goals.
law(( reset(decided(X), q(5), C), C \== 0, catch(( call(C), throw(late(X)) ), late(Z), true) ), Z, [yes(5)]) :- has_goals.
law(( reset(( member(I, [1, 2, 3]), decided(X) ), q(5), C), C \== 0, call(C) ), I-X, [1-yes(5), 2-yes(5), 3-yes(5)]).

% A handler of errors around the goal is around its continuation, too.
caught(X) :- catch(( shift(a), throw(x) ), x, X = caught).
caught_later(X) :- catch(( shift(a), X = fine ), x, X = caught), shift(b).
law(resumed(caught(X), a), X, [caught]).
law(( reset(caught_later(_), a, C), catch(reset(C, b, D), _, fail), catch(( call(D), throw(x) ), x, true) ), x, [x]).
law(( reset(caught_later(X), a, C), reset(C, b, D), call(D) ), X, [fine]).
law(( reset(( shift(a), throw(ball) ), a, C), catch(call(C), Ball, true) ), Ball, [ball]).

fresh_there(X) :- catch(( shift(a), throw(t(1, _)) ), t(A, New), ( New = f(A, Newer), Newer = b, X = New )), Last = New, Last == X.
law(resumed(fresh_there(X), a), X, [f(1, b)]).

% What is under a handler can be any goal, before it has begun and after.
under(1) :- shift(a), catch(( shift(b), ( true -> true ; true ) ), oops, true).
under(2) :- shift(a), catch(( shift(b), ( true ; true ) ), oops, ( fail ; true )).
under(3) :- shift(a), catch(( shift(b), ( member(_, [1, 2]) *-> true ; true ) ), oops, true).
under(4) :- shift(a), catch(( shift(b), \+ fail, once(member(_, [1, 2])) ), oops, true).
under(5) :- shift(a), catch(( shift(b), throw(oops) ), oops, ( true ; true )).
under(6) :- shift(a), catch(( catch(( shift(b), throw(second) ), first, fail) ; true ), second, true).
law(( between(1, 6, I), findall(x, ( reset(under(I), a, C), reset(C, b, D), ( D == 0 -> true ; call(D) ) ), L), length(L, N) ), I-N, [1-1, 2-2, 3-2, 4-1, 5-2, 6-2]).

% State, as an effect
with_state(G, S0, S) :- reset(G, Effect, C), with_state(C, Effect, S0, S).
with_state(0, _, S, S) :- !.
with_state(C, get(S0), S0, S) :- !, with_state(C, S0, S).
with_state(C, put(S1), _, S) :- with_state(C, S1, S).
increase :- shift(get(S)), S1 is S+1, shift(put(S1)).
times(0) :- !.
times(N) :- increase, M is N-1, times(M).
deep(0) :- !.
deep(N) :- M is N-1, deep(M), increase.
law(with_state(times(3000), 0, S), S, [3000]).
law(with_state(deep(300), 0, S), S, [300]).
law(with_state(maplist([X]>>( shift(get(S0)), S1 is S0+X, shift(put(S1)) ), [1, 2, 3]), 0, S), S, [6]).
law(with_state(forall(member(_, [a, b]), true), 7, S), S, [7]).
law(( with_state(( increase, garbage_collect, increase, garbage_collect ), 5, S) ), S, [7]).

% A generator, and two that take turns
from(L) :- member(X, L), shift(yield(X)), fail.
from(_).
each(tree(L, X, R)) :- !, each(L), shift(yield(X)), each(R).
each(nil).
yielded(G, Xs) :- reset(G, Ball, C), ( C == 0 -> Xs = [] ; Ball = yield(X), Xs = [X|Ys], yielded(C, Ys) ).
law(yielded(each(tree(tree(nil, 1, nil), 2, tree(tree(nil, 3, nil), 4, nil))), Xs), Xs, [[1, 2, 3, 4]]).
law(( reset(from([a, b]), Ball, C), ( C == 0 -> R = end ; Ball = yield(R) ) ), R, [a, b, end]).
zipped(G, H, L) :-
    reset(G, B1, C1), reset(H, B2, C2),
    ( C1 \== 0, C2 \== 0 -> B1 = yield(X), B2 = yield(Y), L = [X-Y|L1], zipped(C1, C2, L1) ; L = [] ).
law(zipped(each(tree(nil, 1, tree(nil, 2, nil))), each(tree(tree(nil, a, nil), b, tree(nil, c, nil))), L), L, [[1-a, 2-b]]).

% Handlers in handlers
logged(G, L) :- reset(G, log(X), C), ( C == 0 -> L = [] ; L = [X|L1], logged(C, L1) ).
both :- shift(log(a)), increase, shift(log(b)), increase, shift(get(S)), shift(log(S)).
law(with_state(logged(both, L), 0, S), L-S, [[a, b, 2]-2]).
% The inner handler takes every ball here, and has no clause for this one.
law(logged(with_state(both, 0, S), L), L-S, []).

% A continuation can be called more than once, and is a term that can be copied.
law(( reset(( shift(v(X)), Y = f(X) ), v(Z), C), findall(Y, ( member(Z, [1, 2]), call(C) ), L) ), L, [[f(1), f(2)]]).
law(( reset(( shift_for_copy(v(X)), nb_getval(sum, N), M is N+X, nb_setval(sum, M) ), v(Z), C), nb_setval(sum, 0),
      forall(member(Z, [1, 2, 3]), ( copy_term(C, D), call(D) )), nb_getval(sum, S) ), S, [6]).

% From another module
:- meta_predicate other_module:twice(0).
other_module:twice(G) :- call(G), call(G), other_module:own.
other_module:own :- shift(own).
law(( with_state(resumed(other_module:twice(increase), own), 0, S) ), S, [2]).
law(call_continuation([]), x, [x]).

% Inspecting a choice twice, even across collection, must not take it.
:- dynamic choice_item/1.
choice_item(a).
choice_item(b).
choice_item(c).
next_item(X, Next) :-
    choice_item(X), prolog_current_choice(C),
    ( prolog_choice_attribute(C, type, clause)
    -> prolog_choice_attribute(C, clause, R), garbage_collect,
       prolog_choice_attribute(C, clause, S), R == S, clause(choice_item(Next), true, R)
    ;  Next = end
    ).
law(next_item(X, Y), X-Y, [a-b, b-c, c-end]).
law(( between(1,2,X), prolog_current_choice(C), between(1,3,Y),
      prolog_current_choice(D), prolog_choice_attribute(D,parent,C),
      prolog_choice_attribute(D,type,foreign), prolog_cut_to(C) ), X-Y, [1-1,2-1]).
law(( prolog_current_choice(C), (X = a ; X = b), prolog_current_choice(D),
      prolog_choice_attribute(D,type,jump), prolog_cut_to(C) ), X, [a]).
law(( prolog_current_choice(C), call_cleanup(between(1,3,X),Flag=closed),
      garbage_collect, var(Flag), prolog_cut_to(C) ), X-Flag, [1-closed]).
law(( prolog_current_choice(C), catch((call_cleanup(between(1,3,X),throw(ball)),
                                      prolog_cut_to(C)), ball, X = caught) ), X, [caught]).
law(prolog_cut_to(_), x, raises(instantiation_error)).
law(prolog_choice_attribute(no, type, _), x, raises(type_error(choice,no))).
law(( prolog_current_choice(C), prolog_choice_attribute(C,other,_) ), x,
    raises(domain_error(key,other))).

:- initialization(( check_laws(continuations), halt )).
