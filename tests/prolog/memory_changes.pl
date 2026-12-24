% As memory_swi.pl, for programs that change the arguments of terms.

pick(1). pick(2). pick(3).

% One term, changed in every turn.
changed(N) :- T = c(0, x), change(N, T), T == c(1, x).
change(0, _) :- !.
change(N, T) :- setarg(1, T, N), M is N - 1, change(M, T).
changed_for_good(N) :- T = c(0, x), store(N, T), T == c(1, x).
store(0, _) :- !.
store(N, T) :- nb_setarg(1, T, N), M is N - 1, store(M, T).
changed_and_failed(N) :- T = c(0, x), ( between(1, N, I), nb_setarg(1, T, f(I)), fail ; true ), T == c(f(N), x).
changed_and_undone(N) :- T = c(0, x), ( between(1, N, I), setarg(1, T, f(I)), fail ; true ), T == c(0, x).
% An alternative that is gone in the same turn.
changed_once(N) :- T = c(0, x), change_once(N, T), T == c(f(1), x).
change_once(0, _) :- !.
change_once(N, T) :- once(( pick(_), setarg(1, T, f(N)) )), M is N - 1, change_once(M, T).
% Alternatives and a catcher that see the term as it was.
changed_below(N) :- T = c(0, x), pick(P), T == c(0, x), change(N, T), P == 3, !.
changed_below_two(N) :-
    T = c(0, x), pick(P), setarg(2, T, P), pick(Q), T == c(0, P), change_once(N, T), P+Q == 2+2, !.
changed_in_catch(N) :- T = c(0, x), catch(( change(N, T), throw(out) ), out, true), T == c(0, x).

% A new term in every turn, and an older one that refers to it.
new_terms(N) :- renew(N, c(_, _), T), T == c(1, 1).
renew(0, T, T) :- !.
renew(N, _, T) :- New = c(_, 0), setarg(2, New, N), arg(1, New, N), M is N - 1, renew(M, New, T).
older_refers(N) :- T = c(none), refer(N, T), arg(1, T, X), X == g(1, [1]).
refer(0, _) :- !.
refer(N, T) :- setarg(1, T, g(N, [N])), M is N - 1, refer(M, T).
older_refers_below(N) :- T = c(none), pick(P), arg(1, T, X), X == none, refer(N, T), P == 3, !.
% An array of a hundred elements, each changed many times.
array(N) :- functor(A, a, 100), fill(N, A), arg(1, A, X), integer(X).
fill(0, _) :- !.
fill(N, A) :- I is N mod 100 + 1, setarg(I, A, N), M is N - 1, fill(M, A).
array_below(N) :- functor(A, a, 100), pick(P), arg(1, A, X), var(X), fill(N, A), P == 3, !.
% What comes in at the back goes out at the front.
queue(N) :- Q = q(b(L), b(L)), comes(0, Q), pass(N, Q), goes(X, Q), X == 1.
comes(X, Q) :- arg(2, Q, b([X|T])), setarg(2, Q, b(T)).
goes(X, Q) :- arg(1, Q, b([X|T])), setarg(1, Q, b(T)).
pass(0, _) :- !.
pass(N, Q) :- comes(N, Q), goes(_, Q), M is N - 1, pass(M, Q).

% Terms that a global variable shares with the program.
linked(N) :- T = c(0, x), nb_linkval(key, T), store(N, T), nb_getval(key, K), K == c(1, x), same_term(K, T).
linked_anew(0) :- !.
linked_anew(N) :-
    T = c(N, _), nb_linkval(key, T), setarg(2, T, N), nb_getval(key, K), K == c(N, N), M is N - 1,
    linked_anew(M).
linked_and_failed(N) :-
    ( between(1, N, I), T = c(I, _), nb_linkval(key, T), setarg(2, T, I), fail ; true ),
    nb_getval(key, K), K = c(N, V), var(V).

% Goals that wait for an argument.
waits_and_changes(0) :- !.
waits_and_changes(N) :-
    T = c(X, 0), freeze(X, true), setarg(2, T, N), ( N mod 2 =:= 0 -> setarg(1, T, 1) ; X = 1 ),
    arg(1, T, Y), Y == 1, M is N - 1, waits_and_changes(M).
waits_below_changes(N) :-
    T = c(X, 0), freeze(X, true), pick(P), change(N, T), waits_and_changes(100), P == 3, !, X = 1.
