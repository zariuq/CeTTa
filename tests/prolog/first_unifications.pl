% The head of a clause of a program text takes over what the first goals of its body unify with the
% variables that stand in it. A meta-interpreter sees it, and calls are told apart by it.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(listing)).
:- use_module(library(prolog_clause)).
:- use_module(often).
:- discontiguous law/3.
:- dynamic([kept/2, seen/1]).

r. q(_).
a1(X, Y) :- X = f(_, A, A), q(Y).
a2(X, Y) :- X = f(Z), Z = Y, q(Z).
a3(X, Y) :- f(A) = X, g(A) = Y.
a4(X, Y) :- ( X = a, Y = b ), r.
a5(X, Y) :- X = f(_), !, Y = b.
a6(X, Y) :- r, X = a, Y = b.
a7(X, Y, Z) :- X = Y, Z = a, r.
a8(X, Y) :- X = f(Y), Y = g(_), r.
a9(X, Y) :- X = f(_), q(Y), X = Z, q(Z).
b1(X, X, Y) :- X = a, Y = b.
b2(X, f(Y)) :- Y = a, X = b.
b3(X) :- X = f(X).
b4(X) :- X = [].
b5(X) :- true, X = "abc".
b6(X, Y) :- ( X = a -> true ; Y = b ).
b7(X, Y) :- X == a, Y = b.
b8(X) :- X = 1.5.
b9(X, Y) :- X = f(Z), Y = f(Z), \+ q(Z).
c1(X, Y), X = a => Y = b.
c2(X) => X = f(_).
kept(X, Y) :- X = f(Z), Y = g(Z).
d1 --> [a, b].
d2(X) --> [X], d1.
d3 --> "ab", !.
d4 --> {r}, [a].
d5, "c" --> "ab".
stored(H, (H :- B)) :- clause(H, B).
law(( member(H, [a1(_, _), a2(_, _), a3(_, _), a4(_, _), a5(_, _), a6(_, _), a7(_, _, _), a8(_, _), a9(_, _), b1(_, _, _), b2(_, _)]),
      stored(H, C) ), C,
    [(a1(f(_, A1, A1), B1) :- q(B1)), (a2(f(A2), B2) :- A2 = B2, q(A2)), (a3(f(A3), g(A3)) :- true), (a4(a, b) :- r),
     (a5(f(_), B4) :- !, B4 = b), (a6(A5, B5) :- r, A5 = a, B5 = b), (a7(A6, B6, a) :- A6 = B6, r),
     (a8(f(A7), A7) :- A7 = g(_), r), (a9(A8, B8) :- A8 = f(_), q(B8), A8 = C8, q(C8)), (b1(A9, A9, b) :- A9 = a),
     (b2(b, f(A10)) :- A10 = a)]).
law(( member(H, [b3(_), b4(_), b5(_), b6(_, _), b7(_, _), b8(_), b9(_, _), c1(_, _), c2(_), kept(_, _)]), stored(H, C) ), C,
    [(b3(A11) :- A11 = f(A11)), (b4([]) :- true), (b5("abc") :- true), (b6(A13, B13) :- ( A13 = a -> true ; B13 = b )),
     (b7(A14, B14) :- A14 == a, B14 = b), (b8(1.5) :- true), (b9(f(A15), f(A15)) :- \+ q(A15)), (c1(a, A16) :- !, A16 = b),
     (c2(A17) :- A17 = f(_)), (kept(A18, B18) :- A18 = f(C18), B18 = g(C18))]).
% The terminals of a grammar stand in the head, so a word is told from the others by its letters.
law(( member(H, [d1(_, _), d2(_, _, _), d3(_, _), d4(_, _), d5(_, _)]), clause(H, _) ), H,
    [d1([a, b|A], A), d2(X, [X|_], _), d3([0'a, 0'b|_], _), d4(_, _), d5([0'a, 0'b|C], [0'c|C])]).
word(one) --> [o, n, e].
word(two) --> [t, w, o].
word(ten) --> [t, e, n].
law(( member(W, [[o, n, e], [t, w, o], [t, e, n], [x]]), findall(N, phrase(word(N), W), Ns) ), W-Ns,
    [[o, n, e]-[one], [t, w, o]-[two], [t, e, n]-[ten], [x]-[]]).
shape(X, N) :- X = circle(R), N is R*R.
shape(X, N) :- X = square(A), N is A*A+1.
shape(X, N) :- X = line, N = 0.
law(( member(S, [circle(2), square(2), line]), order(shape(S, _), O) ), O,
    [[cleanup, answer], [cleanup, answer], [cleanup, answer]]).
% Goals that wait for a variable run as soon as the head has given it a value.
w1(X, L) :- X = a, L = [first|_].
w2(X, Y) :- Y = b, X = a, assertz(seen(body)).
law(( retractall(seen(_)), freeze(V, assertz(seen(V))), freeze(W, assertz(seen(W))), w2(V, W), findall(N, retract(seen(N)), Ns),
      msort(Ns, Sorted), last(Ns, Last) ), Sorted-Last, [[a, b, body]-body]).
law(( dif(X, a), w1(X, _) -> R = yes ; R = no ), R, [no]).
law(w1(X, L), X-L, [a-[first|_]]).
% The names in the text are shown, and what a program adds stays as it was added.
law(with_output_to(string(S), ( listing(a2/2), listing(b9/2) )), S,
    ["a2(f(Z), Y) :-\n    Z=Y,\n    q(Z).\n\nb9(f(Z), f(Z)) :-\n    \\+ q(Z).\n\n"]).
law(( member(H, [a2(_, _), a5(_, _)]), clause(H, _, Ref), clause_info(Ref, _, _, _, [variable_names(Names)]),
      findall(N, member(N=_, Names), Ns) ), Ns, [['X', 'Y', 'Z'], ['X', 'Y']]).
% So does the first clause that a program adds. Then the predicate is dynamic.
law(( assertz((e1(X, Y) :- X = f(Z), Y = Z)), assertz((e1(X, Y) :- X = g(Z), Y = Z)), stored(e1(_, _), C) ), C-X-Y-Z,
    [(e1(f(D1), B1) :- B1 = D1)-_-_-_, (e1(A2, B2) :- A2 = g(D2), B2 = D2)-_-_-_]).
text(Name, Lines) :-
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open_string(Text, S), load_files(Name, [stream(S)]), close(S)).
law(( text(on, [":- module(on, []).", "f1(X) :- X = a, atom(b)."]),
      text(off, [":- module(off, []).", ":- set_prolog_flag(optimise_unify, false).", "f1(X) :- X = a, true."]),
      set_prolog_flag(optimise_unify, true), clause(off:f1(X), B), clause(on:f1(Y), C) ), X-B-Y-C,
    [X-(X = a, true)-a-atom(b)]).

:- initialization(( check_laws(first_unifications), halt )).
