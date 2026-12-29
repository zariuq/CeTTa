% The first cut reached supplies the answer. A guard may be observed
% even when it fails. A later clause must not erase that observation.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic seen/1.

kind(X,open) :- var(X), !.
kind(X,numeric) :- number(X), !.
kind(X,text) :- string(X), !.
kind(special,key) :- !.
kind(X,chosen) :- atom(X), assertz(seen(X)), X == name, !.
kind(X,list) :- is_list(X), !.
kind(X,structure) :- compound(X), !.
kind(_,other) :- !.
reverse_kind(chars,X) :- string(X), !.
reverse_kind(seq,X) :- is_list(X), !.
reverse_kind(value,_) :- !.

law(kind(4,R),R,[numeric]).
law(kind(2.5,R),R,[numeric]).
law(kind("λ",R),R,[text]).
law((kind(special,R),\+seen(special)),R,[key]).
law((kind(name,R),findall(T,retract(seen(T)),Ts)),R-Ts,[chosen-[name]]).
law((kind(other,R),findall(T,retract(seen(T)),Ts)),R-Ts,[other-[other]]).
law(kind([],R),R,[list]).
law(kind([1,2],R),R,[list]).
law(kind([a|b],R),R,[structure]).
law(kind([a|R],R),R,[structure]).
law((kind([_V|T],R),var(T)),R,[structure]).
law((kind([V],R),var(V)),R,[list]).
law((kind(X,R),var(X)),R,[open]).
law((X=[a|X],kind(X,R)),R,[structure]).
law((call_cleanup(kind([x],R),D=done),D==done),R,[list]).
law((freeze(V,assertz(seen(V))),kind([V],R),\+seen(_),V=wake,retract(seen(wake))),R,[list]).
% A watched output sees each head that unifies before a failing guard.
law((freeze(R,assertz(seen(R))),kind([x],R),findall(V,retract(seen(V)),L)),R-L,
    [list-[open,numeric,text,chosen,list]]).
law((kind([x],other),\+seen(_)),ok,[ok]).
law(reverse_kind(R,"text"),R,[chars]).
law(reverse_kind(R,[_,1]),R,[seq]).
law(reverse_kind(R,42),R,[value]).
law((between(1,350,I),kind([I],R),R\==list),I,[]).

% The first two clauses do not commit on every input. An opaque
% suffix must keep its effects, exceptions and repeated answers.
partial(X,one) :- atom(X),assertz(seen(a)).
partial(X,two) :- atom(X),assertz(seen(b)).
partial(X,three) :- is_list(X), !.
partial(_,four) :- !.
law((findall(R,partial(a,R),L),findall(V,retract(seen(V)),Vs)),L-Vs,[[one,two,four]-[a,b]]).
law((partial([a],R),\+seen(_)),R,[three]).
before(X,odd) :- is_list(X),throw(visited).
before(_,last) :- !.
law(before([a],_),no,throws(visited)).
law(before(a,R),R,[last]).
uncommitted(X,y) :- is_list(X).
uncommitted(_,z).
law(uncommitted([a],R),R,[y,z]).
different(X,y) :- is_list(X), !.
different(_,[]).
law(different([x],R),R,[y]).
law(different(a,R),R,[[]]).
mistaken(X,yes) :- nonvar(X), is_list(_Other), !.
mistaken(_,no) :- !.
law(mistaken([x],R),R,[no]).

% A new local definition can answer an old call after compilation.
switch(X,list) :- is_list(X), !.
switch(_,rest) :- !.
law(assertz(is_list(unexpected)),no,raises(permission_error(modify,static_procedure,is_list/1))).
law((switch([a],A),redefine_system_predicate(is_list(_)),assertz(is_list(marker)),
     switch([a],B),switch(marker,C)),A-B-C,[list-rest-list]).

:- initialization((check_laws(class_answers),halt)).
