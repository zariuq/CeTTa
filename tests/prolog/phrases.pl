% library(apply_macros): the call of a terminal or of a nonterminal through
% phrase/2,3 as the goal that it stands for.
:- use_module(laws).
:- use_module(library(apply_macros)).
:- discontiguous law/3.

law(expand_phrase(phrase(foo, L), G), L-G, [L-foo(L,[])]).
law(expand_phrase(phrase(foo(X), L, R), G), f(X,L,R,G), [f(X,L,R,foo(X,L,R))]).
law(expand_phrase(call_dcg(foo, L, R), G), f(L,R,G), [f(L,R,foo(L,R))]).
law(expand_phrase(phrase([a,b], L), G), L-G, [L-(L=[a,b])]).
law(expand_phrase(phrase([a,X], L, R), G), f(X,L,R,G), [f(X,L,R,(L=[a,X|R]))]).
law(expand_phrase(phrase("ab", L, R), G), f(L,R,G), [f(L,R,(L=[0'a,0'b|R]))]).
law((member(B, [[], ""]), expand_phrase(phrase(B, L, R), G)), f(L,R,G), [f(L,R,(L=R)), f(A,B,(A=B))]).
law(expand_phrase(phrase(m:foo, L, R), G), f(L,R,G), [f(L,R,m:foo(L,R))]).
law(expand_phrase(phrase(m:[a], L, R), G), f(L,R,G), [f(L,R,m:(L=[a|R]))]).
law(expand_phrase(phrase(call(X,a), L, R), G), f(X,L,R,G), [f(X,L,R,call(X,a,L,R))]).
law(expand_phrase(phrase(foo, [a], []), G), G, [foo([a],[])]).

% Bodies with a control structure are left alone, and so is what is no body.
law((member(B, [(a,b), (a;b), (a->b), (a*->b), {a}, !, _, 1, [a|_], m:_, m:(a,b)]), expand_phrase(phrase(B, _, _), _)), B, []).
law((member(G, [_, 1, foo, phrase(a), phrase(a,b,c,d), call_dcg(a,b), m:phrase(a,b)]), expand_phrase(G, _)), G, []).

% With the places of the parts.
law(expand_phrase(phrase(foo, l), term_position(0,14,0,6,[7-10,12-13]), G, P), G-P, [foo(l,[])-term_position(7,10,7,10,[10-10,10-10])]) .
law(expand_phrase(phrase(foo, l), _, G, P), G-P, [foo(l,[])-_]).

optimised(Flag,Goal) :-
    current_prolog_flag(optimise,Old),
    setup_call_cleanup(set_prolog_flag(optimise,Flag),once(Goal),set_prolog_flag(optimise,Old)).
law(optimised(true,expand_goal(phrase(word(A),Xs),G)),A-Xs-G,[A-Xs-word(A,Xs,[])]).
law(optimised(false,expand_goal(phrase(word(A),Xs),G)),A-Xs-G,[A-Xs-phrase(word(A),Xs)]).
law(optimised(true,expand_goal(phrase(L,L,L),G)),L-G,[L-phrase(L,L,L)]).
law(optimised(true,expand_goal(phrase([a],L,L),G)),L-G,[L-(L=[a|L])]).

:- initialization(( check_laws(phrases), halt )).
