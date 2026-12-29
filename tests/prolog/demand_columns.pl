% A projection is built from occurrences, including duplicates. An
% incomplete key still admits every answer in its original position.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic changing/2.

fixed(box(pair(1,1)),a).
fixed(_,wild).
fixed(box(pair(2,2)),b).
fixed(box(pair(X,X)),same).
fixed(box(pair(1,1)),a).
fixed(box(_),open).
fixed(other,c).
fixed(box(pair(1,Y)),rule(Y)) :- Y == 1.

law(fixed(_,X),X,[a,wild,b,same,a,open,c]).
law(fixed(box(pair(1,1)),X),X,[a,wild,same,a,open,rule(1)]).
law(fixed(box(pair(1,2)),X),X,[wild,open]).
law(fixed(box(pair(2,2)),X),X,[wild,b,same,open]).
law(fixed(box(pair(1,_)),X),X,[a,wild,same,a,open]).
law(fixed(X,a),X,[box(pair(1,1)),box(pair(1,1))]).
law(fixed(box(pair(2,2)),a),yes,[]).
law(fixed(_,missing),yes,[]).

seed(Ref) :-
    retractall(changing(_,_)),
    assertz(changing(k(f(1)),first)), assertz(changing(_,wild)),
    assertz(changing(k(f(2)),other)), assertz(changing(k(f(1)),dup),Ref),
    assertz(changing(k(_),open)), assertz(changing(k(f(1)),dup)).
matches(L) :- findall(X,changing(k(f(1)),X),L).

% Grow past the rebuild boundary during a read. The new call sees
% exactly one surviving copy. The pending retry must still see both.
change(Ref,Now) :-
    erase(Ref), asserta(changing(k(f(1)),front)),
    forall(between(3,18,I),assertz(changing(k(f(I)),I))),
    assertz(changing(k(f(1)),back)), matches(Now),
    garbage_collect_clauses, garbage_collect.
law((seed(R),findall(X-Y,(changing(k(f(1)),X),
        (X==first -> change(R,Y) ; Y=retry)),Before),matches(After)),
    Before-After,
    [[first-[front,first,wild,open,dup,back],wild-retry,dup-retry,open-retry,dup-retry]
     -[front,first,wild,open,dup,back]]).
law((seed(R),snapshot((erase(R),asserta(changing(_,front)),matches(In))),matches(Out)),
    In-Out,[[front,first,wild,open,dup]-[first,wild,dup,open,dup]]).

:- initialization((check_laws(demand_columns),halt)).
