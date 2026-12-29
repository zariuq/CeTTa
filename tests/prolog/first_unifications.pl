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
% Inspection uses variable-first equations, ordered by head position
% in the prefix. A test inside a meta-call stays with that call.
from_right(X) :- f(_) = X, q(X).
in_order(X,Y) :- f(_) = Y, true, g(_) = X, q(X-Y).
late_test(X) :- q(a), f(_) = X, q(X).
opaque_test(X) :- call((f(_)=X, q(X))).
:- dynamic live_test/1.
live_test(X) :- f(_)=X,q(X).
different(X) :- f(a)=X, q(X).
different(X) :- g(a)=X, q(X).
related(X) :- X=f(a), q(X).
related(X) :- X=f(b), q(X).
general(X) :- q(X).
general(X) :- f(_)=X, q(X).
by_position(X,Y) :- f(Y)=X, q(X-Y).
shares(X,Y) :- X=f(Y).
from_later(X,Y) :- Y=f(X), q(X-Y).
law(stored(from_right(_),C), C, [(from_right(X) :- X=f(_),q(X))]).
law(stored(in_order(_,_),C), C, [(in_order(X,Y) :- X=g(_),Y=f(_),true,q(X-Y))]).
law(stored(late_test(_),C), C, [(late_test(X) :- q(a),X=f(_),q(X))]).
law(stored(opaque_test(_),C), C, [(opaque_test(X) :- call((f(_)=X,q(X))))]).
law(stored(live_test(_),C), C, [(live_test(X) :- X=f(_),q(X))]).
law(clause(from_right(other),_),ok,[]).
law(clause(from_right(f(1)),B),B,[(f(1)=f(_),q(f(1)))]).
law(clause(different(f(b)),B),B,[(f(b)=f(a),q(f(b)))]).
law(clause(in_order(_,other),_),ok,[ok]).
law(clause(late_test(other),_),ok,[ok]).
law(clause(live_test(other),_),ok,[ok]).
law((call_cleanup(different(f(a)),D=done),D==done),ok,[ok]).
law((call_cleanup(related(f(a)),D=done),D==done),ok,[ok]).
law((call_cleanup(general(g(a)),D=done),D==done),ok,[ok]).
law((call_cleanup(general(f(a)),D=done),(var(D)->S=open;S=closed)),S,[open,closed]).
law(stored(by_position(_,_),C),C,[(by_position(X,Y) :- X=f(Y),Y=Y,q(X-Y))]).
law(stored(shares(_,_),C),C,[(shares(f(Y),Y) :- Y=Y)]).
law(stored(from_later(_,_),C),C,[(from_later(X,Y) :- Y=f(X),q(X-Y))]).
law((different(X),garbage_collect),X,[f(a),g(a)]).
law((freeze(X,assertz(seen(X))),different(X),findall(V,retract(seen(V)),Vs)),X-Vs,
    [f(a)-[f(a)],g(a)-[g(a)]]).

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
% Even if both values are used later, the first tests form one head.
% A wake observes the other binding. A failed head releases no wake.
whole(X,Y) :- Y=y, true, f(a)=X, q(X-Y).
part(X,Y) :- Y=y, X=f(a), q(X).
more(X,Y) :- Y=y, X=f(a), Y=z, q(X-Y).
barrier(X,Y) :- Y=y, q(k), X=f(a), q(X-Y).
recursive_test(X,Y) :- Y=f(Y), X=f(a), q(X-Y).
state(Tag,T) :- (var(T) -> assertz(seen(free(Tag))) ; assertz(seen(bound(Tag)))).
observed(P, Events) :-
    retractall(seen(_)),
    (freeze(X,state(x,Y)), freeze(Y,state(y,X)), call(P,X,Y), fail ; true),
    findall(E,retract(seen(E)),Events).
law((member(P,[whole,part,more,barrier]),observed(P,Es)), P-Es,
    [whole-[bound(x),bound(y)],part-[bound(x),bound(y)],more-[bound(x),bound(y)],
     barrier-[free(y),bound(x)]]).
law((retractall(seen(_)),
     (freeze(X,assertz(seen(x))), whole(X,other) ; true),
     (freeze(Y,assertz(seen(y))), whole(other,Y) ; true),
     findall(Tag,retract(seen(Tag)),W)),W,[[]]).
cycle_outcome(X,S) :-
    current_prolog_flag(occurs_check,Old),
    setup_call_cleanup(set_prolog_flag(occurs_check,error),
        catch((recursive_test(X,_) -> S=yes ; S=no),error(occurs_check(_,_),_),S=cycle),
        set_prolog_flag(occurs_check,Old)).
law((member(X,[other,f(a)]),cycle_outcome(X,S)), X-S, [other-no,f(a)-cycle]).
% The variables of an output pattern belong to this call. They retain
% their order relative to one made by a later initial equation.
ages(pair(A,B),X,Pause,Order) :-
    X=f(C), q(X), call(Pause), compare(U,A,B), compare(V,B,C), Order=U-V.
law((member(Pause,[true,garbage_collect]),freeze(X,q(X)),ages(_,X,Pause,Order)),
    Order,[(<)-(<),(<)-(<)]).
% The original clause decides which variables occur once. Do not
% repeat the elimination after a use has disappeared.
redundant(X) :- X=f(a), q(k), X=X.
isolated(X) :- X=f(a), _Y=g(X), q(k).
in_data(X) :- X=f(a), q(X=X).
in_call(X) :- X=f(a), call((X=X)).
connected(X) :- X=f(a), X=Y, Y=_Z.
law((member(H,[redundant(_),isolated(_),in_data(_),in_call(_),connected(_)]),stored(H,C)),C,
    [(redundant(f(a)) :- q(k),true), (isolated(f(a)) :- true,q(k)),
     (in_data(X) :- X=f(a),q(X=X)), (in_call(Y) :- Y=f(a),call((Y=Y))),
     (connected(Z) :- Z=f(a),Z=_,true)]).
law(setup_call_cleanup(assertz((kept(X,Y):-q(X),Y=Y),Ref),
     clause(kept(_,_),Body,Ref),erase(Ref)),Body,[(q(_),true)]).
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
