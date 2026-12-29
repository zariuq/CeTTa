% Reflection must expose a callable table layer. Supplying an alternate
% producer fills the same table as a direct call, with shared arguments,
% repeated variants suppressed and open support retained.
:- use_module(laws).
:- use_module(library(prolog_wrap)).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.

:- table edge/2, score(+,min), wide/1 as subsumptive.
:- table tag/2, open_answer/1, restart/1, result/1, once_more/1.
edge(X,X).
tag(a,x).
tag(b,y).
score(a,4).
score(a,2).
wide(y).
open_answer(x).
restart(x).
result(x).
once_more(x).
other.

law(predicate_property(edge(_,_),wrapped(L)),L,[[table]]).
law(predicate_property(other,wrapped(_)),x,[]).
law(current_predicate_wrapper(other,_,_,_),x,[]).
law(current_predicate_wrapper(edge(_,_),N,_,_),N,[table]).
law((current_predicate_wrapper(edge(X,Y),table,W,B),
     B=('$tabling':start_tabling(C,user:edge(A,D),V)),
     blob(C,closure), X==A, Y==D, W==V, var(V), X\==Y),yes,[yes]).
law((current_predicate_wrapper(tag(X,Y),table,W,B),
     W=member(X-Y,[a-b,c-d,a-b]),findall(X-Y,call(B),L),
     findall(P-Q,tag(P,Q),R),msort(L,SL),msort(R,SR)),SL-SR,[[a-b,c-d]-[a-b,c-d]]).
law((current_predicate_wrapper(wide(X),table,W,B),W=member(X,[x,y]),
     findall(X,call(B),L),msort(L,Sorted)),Sorted,[[x,y]]).
law((current_predicate_wrapper(score(k,X),table,W,B),W=member(X,[3,1,2]),
     findall(X,call(B),L)),L,[[1]]).
law((current_predicate_wrapper(score(k,1),table,W,B),W=true,call(B)),yes,
    raises(uninstantiation_error(1))).
law((current_predicate_wrapper(result(X),table,W,B),W=fail,findall(X,call(B),L)),L,[[]]).
law((current_predicate_wrapper(open_answer(X),table,W,B),W=(X=yes,undefined),
     call_delays(call(B),D),D\==true),X,[yes]).
law((current_predicate_wrapper(restart(X),table,W,B),W=throw(restart),call(B)),X,throws(restart)).
law(restart(X),X,[x]).
law((current_predicate_wrapper(once_more(X),table,W,B),
     W=(garbage_collect,X=created),call(B),garbage_collect,once_more(Y)),X-Y,[created-created]).
law(('$wrapped_implementation'(edge(a,X),table,Under),call(Under)),X,[a]).
law((wrap_predicate(edge(X,Y),log,W,(W,X==Y)),
     predicate_property(edge(_,_),wrapped(Names)),
     findall(N,current_predicate_wrapper(edge(_,_),N,_,_),Layers),
     unwrap_predicate(edge/2,log)),Names-Layers,[[log,table]-[log,table]]).

:- initialization((check_laws(table_wrappers),halt),main).
