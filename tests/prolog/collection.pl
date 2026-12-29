% What a program sees is the same whether memory is collected or not. A law has
% a goal, a result, what the result is after the goal, and what the goal says
% on its way, all as in SWI-Prolog. The goal runs twice: gc/0 collects, or does
% nothing. The terms do not change here: collection_changes.pl has that.

:- dynamic([said/1, collects/0]).
:- discontiguous(law/5).
gc :- ( collects -> garbage_collect ; true ).
say(X) :- assertz(said(X)).
either(X, Y) :- ( true ; X = Y ).

% Each alternative sees the bindings that were there when it was left.
law(bound_since, ( ( T = f(X,_), gc, X = 1, gc, say(T), fail ; T = f(2,_), gc ) ),
    T, f(2,_), [f(1,_)]).
law(two_alternatives, ( T = f(X,Y), ( X = 1, ( Y = 2, gc, say(T), fail ; gc, say(T), fail ) ; gc ) ),
    T, f(_,_), [f(1,2), f(1,_)]).
law(shared_part, ( X = g(Y), T = f(X,X), ( gc, Y = 1, gc, fail ; gc ), arg(1,T,A), arg(2,T,B), Y = 2 ),
    A-B, g(2)-g(2), []).
law(joined, ( T = f(A,B,C), ( A = B, gc, B = C, gc, A = 1, say(T), fail ; gc, C = A, gc, B = 2 ) ),
    T, f(X,2,X), [f(1,1,1)]).
law(older_name, ( either(A, x), B = A, gc, B = 3, gc ), A, 3, []).
law(caught, ( T = f(X,Y), catch(( X = 1, gc, Y = 2, gc, throw(b(T)) ), b(Z), gc) ),
    T-Z, f(_,_)-f(1,2), []).
law(caught_outside, ( catch(catch(( X = g(_), gc, throw(b(X)) ), c, true), b(Z), gc) ),
    X-Z, _-g(_), []).
law(solutions, ( findall(X-Y, ( member(X,[1,2]), gc, member(Y,[a,_]), gc ), L), gc ),
    L, [1-a,1-_,2-a,2-_], []).
law(grouped, ( bagof(X, ( member(X-K,[1-A,2-B,3-A]), gc ), L), gc, say(K-L), K == B, gc ),
    A-B, _-_, [_-[1,3], _-[2]]).
law(negated, ( X = f(Y), \+ ( Y = 1, gc, fail ), gc, \+ \+ ( Y = 2, gc ) ), X, f(_), []).
law(first_calls, ( pair(A, B), gc, pair(C, D), gc, A-B == C-D ), D, b(1), []).
pair(a(1), b(1)).
law(cleaned, ( setup_call_cleanup(X = f(Y), ( gc, member(Y,[1,2]), gc ), ( gc, say(X) )) ),
    X, f(1), [f(1)]).
law(in_order, ( L = [_,_,_,_], L = [A,B,C,D], gc, C = A, gc, reverse(L, R), sort(R, S), gc,
                S == [A,B,D] ), true, true, []).
law(cyclic, ( X = f(X,Y), gc, ( Y = 1, gc, arg(1,X,f(_,Z)), say(Z), fail ; gc ), arg(2,X,V) ),
    V, _, [1]).

% Slots that no remaining goal names may lead to variables with a reader.
% The order before binding must be restored on retry, even when a younger
% branch has finished all its temporary cells.
discarded_cells(0) :- !.
discarded_cells(N) :-
    T = box(X), X = end(N), arg(1,T,end(N)),
    K is N-1, discarded_cells(K).
law(unseen_cells, ( functor(T,f,2), arg(1,T,X), arg(2,T,Y), compare(C,X,Y),
                    discarded_cells(500), gc, compare(C,X,Y), X \== Y, X = old, Y = new ),
    T, f(old,new), []).
law(retry_alias, ( functor(T,f,2), arg(1,T,X), arg(2,T,Y), compare(C,X,Y),
                   ( X = Y, Y = chosen, discarded_cells(100), gc, say(T), fail
                   ; gc, var(X), var(Y), X \== Y, compare(C,X,Y) ) ), T, f(_,_), [f(chosen,chosen)]).
law(watched_alias, ( functor(T,f,2), arg(1,T,X), arg(2,T,Y), freeze(X,say(X)),
                     compare(C,X,Y),
                     ( X = Y, discarded_cells(100), gc, Y = branch, fail
                     ; gc, compare(C,X,Y), X = restored, Y = other ) ),
    T, f(restored,other), [branch,restored]).

% Global variables, and what a retry gives back to them.
law(stored, ( nb_setval(k, f(X,_,X)), gc, nb_getval(k, T), gc, T = f(1,Z,W) ), T-Z-W-X,
    f(1,A,1)-A-1-_, []).
law(stored_for_good, ( ( nb_setval(k, f(_,2)), gc, fail ; gc, nb_getval(k, T), gc ) ), T, f(_,2), []).
law(set, ( b_setval(v, f(X)),
           ( X = 1, gc, b_setval(v, g(X)), gc, b_getval(v, A), say(A), fail ; true ), gc,
           b_getval(v, B) ), B, f(_), [g(1)]).
law(two_set, ( b_setval(v, 1), b_setval(w, f(_)),
               ( b_setval(v, f(A)), gc, A = 1, b_setval(w, h(A)), gc, b_getval(v, P), b_getval(w, Q),
                 say(P-Q), fail ; gc ), b_getval(v, R), b_getval(w, S) ), R-S, 1-f(_), [f(1)-h(1)]).
law(set_and_cut, ( b_setval(v, 0),
                   ( member(X, [1,2]), b_setval(v, X), gc, once(( member(_, [a,b]), b_setval(v, f(X)) )), gc,
                     once(( member(_, [a,b]), b_setval(v, g(X)) )), gc, b_getval(v, V), say(V), fail
                   ; gc, b_getval(v, W) ) ), W, 0, [g(1),g(2)]).
law(set_and_caught, ( b_setval(v, 0), b_setval(w, 0),
                      catch(( b_setval(v, 1), gc, once(( member(_, [a,b]), b_setval(w, 1) )), gc,
                              catch(( b_setval(v, 2), b_setval(w, 2), gc, throw(x) ), x, true), gc,
                              b_getval(v, A), b_getval(w, B), say(A-B), throw(y) ), y, true),
                      gc, b_getval(v, C), b_getval(w, D) ), C-D, 0-0, [1-1]).
law(set_for_good, ( b_setval(v, 1),
                    ( b_setval(v, 2), gc, nb_setval(v, 3), gc, b_setval(v, 4), gc,
                      once(( member(_, [a,b]), b_setval(v, 5) )), gc, fail
                    ; gc, b_getval(v, V) ) ), V, 3, []).
law(set_in_a_snapshot, ( b_setval(v, 0), ( snapshot(( once(( member(_, [a,b]), b_setval(v, 1) )), gc,
                                                      b_setval(v, 2), gc )), b_getval(v, V), say(V), fail
                                         ; gc, b_getval(v, W) ) ), W, 0, [2]).
law(list_stored, ( length(L, 3), nb_setval(k, L), gc,
                   ( nb_getval(k, M), member(E, M), E = x, gc, say(M), fail ; true ), gc,
                   nb_getval(k, N) ), N, [_,_,_], [[x,_,_],[_,x,_],[_,_,x]]).
law(accumulated, ( nb_setval(k, []),
                   ( between(1, 40, I), nb_getval(k, L), nb_setval(k, [I|L]), 0 is I mod 10, gc, fail
                   ; true ), gc, nb_getval(k, [H|T]), length(T, N) ), H-N, 40-39, []).
law(stored_and_thrown, ( catch(( b_setval(v, f(A)), gc, A = 1, nb_setval(k, g(A,_)), gc, throw(x(A)) ),
                               x(B), true), gc, nb_getval(k, K) ), B-K, 1-g(1,_), []).

% What waits for a variable.
law(woken, ( freeze(X, say(w(X))), gc, X = 1 ), X, 1, [w(1)]).
law(woken_in_order, ( freeze(X, say(a)), freeze(X, say(b)), gc, freeze(X, say(c)), gc, X = 1 ),
    X, 1, [a,b,c]).
law(woken_by_a_term, ( freeze(X, say(x)), freeze(Y, say(y)), freeze(Z, say(z)), gc, f(X,Y,Z) = f(1,2,3) ),
    X, 1, [x,y,z]).
law(waits_in_one, ( ( freeze(X, say(w)), gc, X = 1, fail ; gc, X = 2, say(end) ) ), X, 2, [w,end]).
law(waits_in_both, ( freeze(X, say(w(X))), ( X = 1, gc, fail ; gc, X = 2 ) ), X, 2, [w(1),w(2)]).
law(waited_before, ( freeze(X, say(X)), forall(member(X,[1,2]), gc), gc, X = 3 ), X, 3, [1,2,3]).
law(waiting_list, ( freeze(A, say(A)), freeze(B, say(B)), freeze(C, say(C)), L = [A,B,C], gc,
                    ( L = [1,2,3], fail ; gc, L = [_,b,_] ) ), L, [_,b,_], [1,2,3,b]).
law(fails_when_woken, ( freeze(X, fail), ( gc, X = 1 -> R = no ; gc, R = yes ) ), R-X, yes-_, []).
law(several_answers, ( findall(X, ( freeze(X, ( member(Y,[a,b]), gc, say(Y) )), gc, X = 1 ), L) ),
    L, [1,1], [a,b]).
law(collected_when_woken, ( freeze(X, ( gc, say(in) )), X = 1, gc ), X, 1, [in]).
% A head wakes goals before its body has made any variable.
law(woken_by_a_head, ( freeze(X, ( gc, say(x) )), opened(X, B), gc ), X-B, f(_)-b(1), [x]).
opened(f(_), B) :- pair(_, B).
law(joined_by_a_head, ( freeze(X, say(x)), freeze(Y, say(y)), same(X, Y, B), gc, X = 1 ), Y-B, 1-b(1), [x,y]).
same(X, X, B) :- pair(_, B).
law(joined_waiting, ( freeze(X, say(x)), freeze(Y, say(y)), gc, X = Y, say(joined), gc, X = 1 ),
    Y, 1, [joined,x,y]).
law(waits_for_a_value, ( freeze(X, say(Y)), ( Y = 1, gc, X = a, fail ; gc, Y = 2, gc, X = b ) ),
    Y, 2, [1,2]).
law(waits_for_a_chain, ( freeze(X, Y = X), freeze(Y, Z = Y), freeze(Z, say(Z)), gc, X = 1, gc ),
    Z, 1, [1]).
law(only_a_name, ( freeze(X, say(w)), either(X, 0), Y = X, gc, Y = 1 ), X, 1, [w]).
law(thrown_when_woken, ( catch(( freeze(X, throw(b(X))), gc, X = 1 ), b(E), true), gc ), E-X, 1-_, []).
law(waits_for_both, ( when(ground(X+Y), say(ground)), gc, X = 1, gc, say(one), Y = 2, say(two) ),
    X+Y, 1+2, [one,ground,two]).
law(waits_for_either, ( when((nonvar(X);nonvar(Y)), say(one)), gc, Y = 2, gc, X = 1 ),
    X+Y, 1+2, [one]).
law(different, ( dif(X, Y), gc, ( X = 1, Y = 1 -> R = no ; R = yes ), gc, X = 1, Y = 2 ),
    R-X-Y, yes-1-2, []).
law(different_terms, ( dif(f(X,Y), f(1,2)), gc, X = 1, gc, ( Y = 2 -> R = no ; R = yes ) ),
    R, yes, []).
law(all_different, ( dif(X,Y), dif(Y,Z), dif(X,Z), gc, X = 1, gc, Y = 2, gc,
                     findall(Z, ( member(Z,[1,2,3]), gc ), L) ), L, [3], []).
law(waits_in_a_copy, ( freeze(X, true), copy_term(X, Y), gc, frozen(X, G), frozen(Y, H), gc,
                       G = freeze(A, _), H = freeze(B, _), A == X, B == Y, A \== B ), true, true, []).
law(waits_in_a_solution, ( findall(X, ( freeze(X, say(X)), gc ), [Y]), gc, Y = 1 ), X, _, [1]).
% What solutions add to a free variable of the goal stays with it.
law(different_in_a_group, ( bagof(N, ( member(N,[1,2]), dif(E,N), gc ), L), gc,
                            findall(E, ( member(E,[1,2,3]), gc ), Es) ), L-Es, [1,2]-[3], []).
law(different_in_a_set, ( setof(N-D, ( member(N,[2,1]), dif(E-D,N-b), gc ), L), gc, E = 1, gc,
                          L = [_-A,_-B], findall(A-B, ( A = a, B = b ; A = b ; B = b, A = c ), Ds) ),
    Ds, [a-b,c-b], []).
law(group_waits, ( bagof(N, ( member(N,[1,2,3]), freeze(E, say(N)), gc ), L), gc, E = 7 ),
    L-E, [1,2,3]-7, [3,2,1]).
law(group_waited, ( freeze(E, say(0)), bagof(N, ( member(N,[1,2]), gc, freeze(E, say(N)) ), L), gc,
                    say(L), E = 7 ), E, 7, [[1,2],0,0,2,0,1]).
law(attributes_of_a_group, ( put_attr(E, m, 0), bagof(N, ( member(N,[1,2,3]), put_attr(E, m, N), gc ), L),
                             gc, get_attr(E, m, V) ), L-V, [1,2,3]-0, [1-2,2-3,3-0]).
m:attr_unify_hook(A, Y) :- ( attvar(Y) -> get_attr(Y, m, B) ; B = Y ), user:say(A-B).
law(waits_in_a_scope, ( setup_call_cleanup(freeze(X, say(w)), gc, ( gc, X = 1 )), say(after) ),
    X, 1, [w,after]).
law(goals_of_a_copy, ( freeze(X, foo(Y)), gc, copy_term(X-Y, C, Gs), gc, C = 1-2, length(Gs, N) ),
    N-X-Y, 1-_-_, []).
law(counted, ( call_residue_vars(( freeze(X, true), gc ), Vs), gc, length(Vs, N), X = 1 ), N, 1, []).
law(counted_unseen, ( call_residue_vars(( freeze(_, true), gc ), Vs), length(Vs, N) ), N, 1, []).
law(counted_in_both, ( call_residue_vars(( freeze(_, true), gc,
                         call_residue_vars(( freeze(_, true), gc, freeze(_, true), gc ), Us),
                         length(Us, M), gc ), Vs), length(Vs, N) ), M-N, 2-3, []).
law(counted_again, ( findall(N, ( call_residue_vars(( member(K,[1,2]), many(K), gc ), Vs), gc,
                                  length(Vs, N) ), L) ), L, [1,2], []).
many(0) :- !.
many(N) :- freeze(_, true), M is N-1, many(M).
law(many_forgotten, ( many(3000), gc, freeze(X, say(w)), many(3000), gc, X = 1 ), X, 1, [w]).

% Attributes, and what a retry gives back to them.
law(attribute, ( put_attr(X, a, v(Y)),
                 ( Y = 1, gc, get_attr(X, a, V), say(V), fail ; gc, get_attr(X, a, W) ) ),
    W, v(_), [v(1)]).
law(attribute_changed, ( put_attr(X, a, 1),
                         ( put_attr(X, a, 2),
                           ( put_attr(X, a, 3), gc, get_attr(X, a, V), say(V), fail
                           ; gc, get_attr(X, a, V), say(V), fail )
                         ; gc, get_attr(X, a, V) ) ), V, 1, [3,2]).
law(attribute_removed, ( put_attr(X, a, 1), put_attr(X, b, 2), gc, del_attr(X, a), gc, get_attr(X, b, V),
                         \+ get_attr(X, a, _) ), V, 2, []).
law(removed_in_one, ( freeze(X, true),
                      ( member(_,[1,2]), del_attr(X, freeze), gc, frozen(X, G), say(G), fail
                      ; gc, frozen(X, freeze(_, _)) ) ), true, true, [true,true]).
law(attribute_seen_from_below, ( put_attr(X, a, Y), ( ones(50, Y), gc, fail ; gc, get_attr(X, a, V) ) ),
    V, _, []).
ones(0, []) :- !.
ones(N, [1|T]) :- M is N-1, ones(M, T).
% A variable gets a new place in the standard order with its first attribute.
law(attribute_in_order, ( T = f(A,B,C), put_attr(B, m, 1), gc, sort([C,B,A], L), gc, L == [A,C,B],
                          T = f(_,_,_) ), true, true, []).
law(attributes_in_order, ( T = f(A,B,C,D), put_attr(D, m, 1), put_attr(B, m, 2), gc, A = C, gc,
                           sort([D,C,B,A], L), gc, L == [A,D,B], T = f(_,_,_,_) ), true, true, []).

% Goals that wait for a variable of a stored term.
law(waits_in_a_global, ( freeze(X, say(w(X))), b_setval(v, X), gc, b_getval(v, Y), gc, Y = 1 ),
    X, 1, [w(1)]).
law(waits_in_a_stored_copy, ( freeze(X, say(w)), nb_setval(k, X), gc, nb_getval(k, Y), gc, Y = 1 ),
    X, _, [w]).
law(waits_for_good, ( ( freeze(X, say(w)), nb_setval(k, X), gc, fail ; gc, nb_getval(k, Y), gc, Y = 1 ) ),
    X-Y, _-1, [w]).
law(waits_and_more, ( ( freeze(X, say(w)), nb_setval(k, X), gc, nb_getval(k, Y), gc,
                        freeze(Y, say(more)), gc, Y = 1, gc, fail
                      ; gc, nb_getval(k, Y), gc, Y = 2 ) ), X-Y, _-2, [w,more,w]).
law(waits_twice_stored, ( freeze(X, say(X)), nb_setval(k, f(X,X)),
                          ( gc, nb_getval(k, f(A,B)), gc, A == B, say(same), fail
                          ; gc, nb_getval(k, f(C,_)), gc, C = 7 ) ), C, 7, [same,7]).
law(stored_and_replaced, ( freeze(X, say(w(X))), nb_setval(k, X), gc, nb_setval(k, 0), gc, X = 1, gc ),
    X, 1, [w(1)]).
law(set_and_restored, ( b_setval(v, 0), freeze(X, say(X)),
                        ( b_setval(v, X), gc, fail ; gc, b_getval(v, Y) ), gc, X = 3 ), Y, 0, [3]).
law(different_stored, ( dif(X, a), nb_setval(k, p(X,X)), gc, nb_getval(k, p(A,B)), gc,
                        ( A = a -> R = no ; R = yes ), gc, B = b ), R-A, yes-b, []).
law(attribute_stored, ( put_attr(X, a, 1), nb_setval(k, X),
                        ( gc, nb_getval(k, Y), put_attr(Y, a, 2), gc, get_attr(Y, a, V), say(V), fail
                        ; gc, nb_getval(k, Y), get_attr(Y, a, V) ) ), V, 1, [2]).

right(N) :-
    law(N, G, R, X, S),
    retractall(said(_)),
    \+ \+ ( catch(once(G), _, fail), copy_term_nat(R, C), C =@= X ),
    findall(Y, said(Y), Ys),
    Ys =@= S.
% One loop tries all laws. It must come back for each of them, whatever the
% goals before have left, and take back every name.
wrong(Ns, Ws) :- findall(N, right(N), Rs), ( var(N) -> subtract(Ns, Rs, Ws) ; Ws = Ns ).

check :-
    findall(N, clause(law(N, _, _, _, _), _), Ns),
    retractall(collects), wrong(Ns, Before),
    assertz(collects), wrong(Ns, After),
    (   Before-After == []-[]
    ->  length(Ns, L),
        format("PASS: ~d goals see the same with and without a collection~n", [L])
    ;   format("FAIL: ~q, and with collections ~q~n", [Before, After]), halt(1)
    ).

% A variable that was joined and freed again is free for the next solution.
% Nothing else has a value here.
joined :-
    catch(once(( freeze(X, true), freeze(Y, true), garbage_collect, X = Y, garbage_collect, X = 1 )),
          _, fail),
    Y == 1.
twice :- findall(N, ( member(N, [1,2]), \+ \+ joined ), Ns), Ns == [1,2].
:- initialization(( twice -> true ; write('FAIL: a solution is lost'), nl, halt(1) )).
:- initialization(( check, halt )).
