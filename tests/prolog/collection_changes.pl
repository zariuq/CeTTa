% The same for a program that changes its terms, and what a collection leaves
% of the changes.

:- include(collection).

% A retry takes back what setarg/3 wrote, and nothing else.
law(changed, ( T = f(1,X,_), ( setarg(1, T, b), gc, X = c, gc, say(T), fail ; gc ) ),
    T, f(1,_,_), [f(b,c,_)]).
law(changed_twice, ( T = box(a), ( setarg(1, T, b), setarg(1, T, a), gc, nb_setarg(1, T, c), fail ; gc ) ),
    T, box(a), []).
law(changed_for_good, ( T = box(a), ( gc, nb_setarg(1, T, c), gc, fail ; gc ) ), T, box(c), []).
law(bound_and_changed, ( T = box(X,_), ( X = 1, gc, setarg(1, T, 2), gc, say(T-X), fail ; gc ) ),
    T-X, box(A,_)-A, [box(2,_)-2]).
law(counted, ( T = c(0), ( member(_, [a,b,c,d]), arg(1, T, N), M is N+1, nb_setarg(1, T, M), gc, fail
                         ; true ) ), T, c(4), []).
law(each_element, ( length(L, 3), T = v(L), ( member(E, L), E = x, gc, setarg(1, T, E), gc, say(T-L), fail
                                            ; gc ) ),
    T, v([_,_,_]), [v(x)-[x,_,_],v(x)-[_,x,_],v(x)-[_,_,x]]).
law(joined_and_changed, ( T = t(A,B), A = B, gc, setarg(1, T, q), gc ), T-A-B, t(q,q)-q-q, []).
law(shared_and_changed, ( T = t(_), S = s(T,T), setarg(1, T, z), gc, say(S), setarg(1, S, k), gc ),
    S-T, s(k,t(z))-t(z), [s(t(z),t(z))]).
law(pushed, ( T = t([]), ( between(1, 40, I), arg(1, T, L), nb_setarg(1, T, [I|L]), 0 is I mod 10, gc,
                           fail ; true ), gc, arg(1, T, [H|R]), length(R, N) ), H-N, 40-39, []).

% Terms that are linked, not copied.
law(linked, ( T = box(_), ( X = q(Z), gc, nb_linkarg(1, T, X), gc, Z = 5, gc, say(T), fail ; gc ) ),
    T, box(q(_)), [box(q(5))]).
law(linked_and_changed, ( T = box(a,_), nb_linkval(k, T), gc,
                          ( setarg(1, T, b), gc, nb_getval(k, S), say(S), fail ; gc ), nb_getval(k, U) ),
    U-T, box(a,A)-box(a,A), [box(b,_)]).
law(part_linked, ( T = s(a), nb_linkval(k, T),
                   ( setarg(1, T, u(Y)), gc, arg(1, T, X), nb_linkval(j, X), gc, Y = 1, gc, fail ; gc ),
                   nb_getval(k, A), nb_getval(j, B) ), A-B, s(a)-u(_), []).
law(linked_twice, ( F = [_|none], B = g([1],none), A = g(B,[none,1]),
                    ( N = f([B|1]), gc, nb_linkarg(1, F, N), gc, nb_setval(k, 0), gc, nb_linkval(k, A), fail
                    ; gc ) ), F, [f([g([1],none)|1])|none], []).
law(linked_when_bound, ( F = [_|D], B = g([1],D),
                         ( D = none, gc, nb_linkval(k, B),
                           ( N = f([B|1]), gc, nb_linkarg(1, F, N), gc, fail ; gc ), say(F), fail ; gc ) ),
    F, [f([g([1],D)|1])|D], [[f([g([1],none)|1])|none]]).
% A retry can close a cycle that the present terms do not show. The terms are
% made within the alternative, so it is the store for good that saves them.
law(closed_at_retry, ( ( functor(T, t, 1), functor(W, w, 1), setarg(1, T, W), nb_linkval(k, T), gc,
                         setarg(1, T, 0), gc, nb_linkarg(1, W, T), gc, fail ; gc ),
                       nb_getval(k, X), in_a_circle(X, C) ), C, circle(2), []).
law(closed_by_a_third, ( ( functor(A, a, 1), functor(B, b, 1), functor(D, c, 1), setarg(1, A, B),
                           nb_linkval(k, A), gc,
                           setarg(1, A, 0), gc, nb_linkarg(1, B, D), gc, nb_linkarg(1, D, A), gc, fail
                         ; gc ), nb_getval(k, X), in_a_circle(X, C) ), C, circle(3), []).
law(linked_twice, ( ( functor(T, t, 1), functor(W, w, 1), nb_linkval(k, T), nb_linkarg(1, T, W), gc,
                      setarg(1, T, 0), gc, nb_linkarg(1, T, W), gc, nb_linkarg(1, W, T), gc, fail ; gc ),
                    nb_getval(k, X), in_a_circle(X, C) ), C, circle(2), []).
% Another value came for good, so no retry brings the linked term back.
law(link_overwritten, ( nb_linkval(k, f(_)), nb_setval(k, 1),
                        ( b_setval(k, 2), gc, nb_getval(k, A), gc, say(A), fail ; gc ), nb_getval(k, V) ),
    V, 1, [2]).
law(link_deleted, ( nb_linkval(k, f(_)), nb_delete(k), ( set_many(20), gc, b_getval(n7, A), gc, say(A), fail
                                                       ; gc ) ), true, true, [7]).

% An argument for which something waits.
law(waits_and_changed, ( T = box(X), freeze(X, say(w(X))), gc, setarg(1, T, 3), gc ), T-X, box(3)-3, []).
law(waits_changed_restored, ( T = box(_), ( arg(1, T, X), freeze(X, say(w(X))), gc, setarg(1, T, q), gc,
                                            say(T), fail ; gc, arg(1, T, Y), Y = 5 ) ),
    T, box(5), [box(q)]).
law(joined_changed_restored, ( T = box(X,Y), freeze(X, say(x)), gc,
                               ( X = Y, gc, setarg(2, T, z), gc, T = box(1,A), say(A), fail
                               ; gc, T = box(2,3) ) ), T, box(2,3), [x,z,x]).

% A copy of such a variable is a variable of its own. An argument of the copied
% term refers to it, and another value of that argument does not change it.
law(copy_changed, ( freeze(X, say(w(X))), copy_term(g(X)-X, G-Y), gc, setarg(1, G, z), gc, Y = 1 ),
    G-Y, g(z)-1, [w(1)]).
law(duplicate_changed, ( freeze(X, say(w(X,Z))), freeze(Z, say(v(X,Z))), duplicate_term(g(X,Z), G),
                         gc, G = g(A,B), setarg(1, G, y), setarg(2, G, z), gc, A = 1, B = 2 ),
    G, g(y,z), [w(1,_),v(1,2)]).
law(stored_copy_changed, ( freeze(X, say(w(X))), nb_setval(k, g(X)-X), gc, nb_getval(k, G-Y),
                           setarg(1, G, z), gc, Y = 1 ), G-Y, g(z)-1, [w(1)]).
law(thrown_copy_changed, ( freeze(X, say(w(X))), catch(throw(g(X)-X), G-Y, true), gc,
                           setarg(1, G, z), gc, Y = 1 ), G-Y, g(z)-1, [w(1)]).
law(copied_argument_changed, ( T = h(0), freeze(X, say(w(X))), nb_setarg(1, T, g(X)-X), gc,
                               T = h(G-Y), setarg(1, G, z), gc, Y = 1 ), T, h(g(z)-1), [w(1)]).
law(changed_when_woken, ( T = g(X), freeze(X, ( setarg(1, T, z), say(w(X)) )), copy_term(T, G), gc,
                          G = g(Y), Y = 1 ), T-G, g(_)-g(z), [w(1)]).
law(copy_differs, ( dif(X, b), copy_term(g(X)-X, G-Y), gc, setarg(1, G, z), gc,
                    ( Y = b -> R = no ; R = yes ), gc, Y = c ), R-G, yes-g(z), []).
law(copied_in_order, ( T = f(_,X,g(_),_), freeze(X, true), copy_term(T, U), gc, in_order(U) ),
    true, true, []).
% The first arguments lead back to X after N steps, and so do those of a copy.
in_a_circle(X, circle(N)) :- cyclic_term(X), back_after(X, X, 1, N), copy_term(X, Y), Y =@= X, Y = X.
back_after(X, T, I, N) :- arg(1, T, S), ( S == X -> N = I ; I < 9, J is I+1, back_after(X, S, J, N) ).
in_order(f(A,B,g(C),D)) :- sort([D,C,B,A], L), gc, L == [A,D,B,C].
set_many(N) :- ( N =:= 0 -> true ; atom_concat(n, N, K), b_setval(K, N), M is N-1, set_many(M) ).
