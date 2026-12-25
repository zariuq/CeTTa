% No text here shows that arguments are assigned, before a goal calls late/0.
% Then the terms of the goal that runs get places. refusal.c runs the cases,
% each in a session of its own, with every request for memory refused.

:- dynamic(put/3).
:- dynamic(case/1).
late :- clause(put(_,_,_),_), !.
late :- term_to_atom(C,'(put(N,T,V) :- setarg(N,T,V))'), assertz(C).

big(0,T) :- !, T = f(_,[],"text").
big(N,f(N,T,_)) :- M is N-1, big(M,T).

case(term) :- T = pt(1,2), S = in(T), late, put(1,T,5), S == in(pt(5,2)).
case(live) :- big(20,T), late, put(3,T,x), arg(3,T,x), arg(2,T,f(19,_,V)), var(V).
case(retry) :- T = p(_,b), member(X,[1,2]), late, put(1,T,X), X == 2, T == p(2,b).
case(found) :- findall(T,(member(X,[1,2]),T = p(X),late,put(1,T,X-X)),L), L == [p(1-1),p(2-2)].
case(waiting) :- T = q(c), freeze(X,put(1,T,X)), late, X = 5, T == q(5).
case(values) :- nb_setval(v,pt(1,2)), nb_getval(v,T), b_setval(w,q(T)), late, put(1,T,5),
    nb_getval(v,V), V == pt(5,2), b_getval(w,W), W == q(pt(5,2)).
case(cleanup) :- setup_call_cleanup(S = c(0),(late,put(1,S,1)),nb_setval(z,S)), nb_getval(z,Z), Z == c(1).
case(ball) :- catch((T = b(1),late,put(1,T,2),throw(T)),b(N),true), N == 2.
case(listed) :- findall(N,(current_op(700,xfx,N),late),L), findall(N,current_op(700,xfx,N),M), L == M.
case(text) :- findall(B-C,(sub_atom(abc,B,1,_,C),late),L), L == [0-a,1-b,2-c].
case(cyclic) :- T = f(T,1), late, put(2,T,2), arg(1,T,U), arg(2,U,N), N == 2.

asked(before(values)) :- !, nb_setval(v,pt(0,0)).
asked(after(values)) :- !, nb_getval(v,V), once(member(V,[pt(0,0),pt(1,2),pt(5,2)])).
asked(_).
