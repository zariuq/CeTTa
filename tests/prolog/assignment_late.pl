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
case(kept_list) :-
    nb_setval(seq,[1,two,3,4,5,6,7,8,9]), garbage_collect, late,
    nb_getval(seq,L), put(1,L,one), nb_getval(seq,R), same_term(L,R),
    R == [one,two,3,4,5,6,7,8,9].
case(kept_retry) :-
    nb_setval(seq,[a,b,c]), (b_setval(seq,other),garbage_collect,fail;true),
    nb_getval(seq,X), X == [a,b,c].
case(kept_pinned) :-
    findall(I,between(1,270,I),L), nb_setval(seq,L), garbage_collect,
    (b_setval(seq,other),garbage_collect,fail;true),
    garbage_collect, nb_getval(seq,X), X == L,
    late, put(1,X,changed), nb_getval(seq,Y), same_term(X,Y), Y=[changed,2|_],
    L=[1,2|_], nb_delete(seq).
case(repeated_integer) :-
    findall(17,between(1,32,_),L), nb_setval(seq,L), nb_getval(seq,X),
    X=[17|T], late, put(1,T,different), garbage_collect,
    nb_getval(seq,Y), same_term(X,Y), Y=[17,different,17|_],
    L=[17,17,17|_], nb_delete(seq).
case(private_length) :-
    findall(N,(findall(g(I,[I,I]),between(1,40,I),L),length(L,N)),[40]),
    findall(N,(findall(X,(X=a;X=f(1);X=f(_)),List),length(List,N)),[3]).
:- dynamic ground_path/2.
case(ground_path) :-
    retractall(ground_path(_,_)), T=[a,[b,[c,[stop]]]],
    assertz(ground_path(one,T)), assertz(ground_path(two,T)),
    ground_path(one,[_,X]),ground_path(two,[_,Y]),
    late,put(1,X,changed),Y=[b,_],X=[changed,_],
    retractall(ground_path(one,_)), garbage_collect_clauses, garbage_collect,
    ground_path(two,T).

asked(before(values)) :- !, nb_setval(v,pt(0,0)).
asked(after(values)) :- !, nb_getval(v,V), once(member(V,[pt(0,0),pt(1,2),pt(5,2)])).
asked(_).
