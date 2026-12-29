"""What the queries of one session see of each other's terms, and of the texts and the
operators that are given between them.

    python3 tests/prolog/queries.py CETTA [--swipl SWIPL] [NAME...]

Each case is a fresh session of the SWI profile at the prompt. Its queries
report with writeq(out(...)). Variables are renamed in the order in which a
report shows them, so that a report also tells which of them are the same.

At the end of a query SWI-Prolog takes back what the query has bound, also
within its own terms. Cases about values that stay therefore begin with
nb_setval/2, whose copy no query takes back.

With --swipl the same queries go to SWI-Prolog, which must give the results
that are listed here.
"""
import argparse
import re
import subprocess
import sys

# put(N,T,V) is setarg(N,T,V), but no text shows that before a goal calls late/0.
LATE = ("dynamic(put/3),"
        "assertz((late:-term_to_atom(C,'(put(N,T,V):-setarg(N,T,V))'),assertz(C))).")

# name: (queries, reports)
CASES = {
    "closed list across collections": ([
        "once((numlist(1,1025,L),nb_setval(seq,L))).",
        "garbage_collect, garbage_collect.",
        "once((nb_getval(seq,L),length(L,N),nth1(505,L,V),last(L,Z),writeq(out(N,V,Z)),nl)).",
        "once((nb_getval(seq,L),nb_getval(seq,M),same_term(L,M),nb_setarg(1,M,changed))).",
        "once((garbage_collect,nb_getval(seq,[X,Y|_]),writeq(out(X,Y)),nl)).",
    ], ["out(1025,505,1025)", "out(changed,2)"]),
    "stored list late assignment": ([
        "nb_setval(seq,[one,two,three]).",
        "once((garbage_collect,nb_getval(seq,L),nb_setarg(1,L,x),nb_getval(seq,R),"
        "same_term(L,R),writeq(out(R)),nl)).",
        "once((garbage_collect,nb_getval(seq,L),setarg(1,L,y),writeq(out(L)),nl)).",
        "once((garbage_collect,nb_getval(seq,L),writeq(out(L)),nl)).",
    ], ["out([x,two,three])", "out([y,two,three])", "out([x,two,three])"]),
    "stored list rollback": ([
        "nb_setval(seq,[a,b,c]).",
        "( b_setval(seq,[x,y]),garbage_collect,fail ; nb_getval(seq,L),writeq(out(L)),nl ).",
        "( b_setval(seq,temporary),nb_setval(seq,[z,0]),garbage_collect,fail ; "
        "nb_getval(seq,L),writeq(out(L)),nl ).",
        "once((garbage_collect,nb_delete(seq),\\+nb_current(seq,_),writeq(out(deleted)),nl)).",
    ], ["out([a,b,c])", "out([z,0])", "out(deleted)"]),
    "stored list with delayed tail": ([
        "once((dif(T,ban),nb_setval(seq,[a,b,c|T]))).",
        "once((garbage_collect,nb_getval(seq,[a,b,c|T]),\\+ T=ban,T=good,writeq(out(T)),nl)).",
        "once((nb_getval(seq,[a,b,c|T]),\\+T=ban,T=second,writeq(out(T)),nl)).",
    ], ["out(good)", "out(second)"]),
    "retained term across queries": ([
        "once(('$fast_record'(pair(X,X),H),nb_setval(saved,H))).",
        "once((garbage_collect,nb_getval(saved,H),'$fast_recorded'(H,pair(1,Y)),"
        "writeq(out(Y)),nl)).",
        "once((nb_getval(saved,H),nb_delete(saved),garbage_collect,"
        "'$fast_recorded'(H,P),writeq(out(P)),nl)).",
    ], ["out(1)", "out(pair(A,A))"]),
    # A term that two global variables share stays shared for later queries,
    # and the value of nb_setval/2 is a copy.
    "shared part": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_linkval(r,B),nb_setval(c,B))).",
        "once((nb_getval(l,left(X)),nb_setarg(1,X,b),nb_getval(r,Y),nb_getval(c,Z),"
        "writeq(out(Y,Z)),nl)).",
    ], ["out(box(b),box(a))"]),
    "shared part, changed through the other name": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_linkval(r,B),nb_setval(c,B))).",
        "once((nb_getval(r,X),nb_setarg(1,X,b),nb_getval(l,left(Y)),nb_getval(c,Z),"
        "writeq(out(Y,Z)),nl)).",
    ], ["out(box(b),box(a))"]),
    "seen in a third query": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_linkval(r,B),nb_setval(c,B))).",
        "once((nb_getval(l,left(X)),nb_setarg(1,X,b))).",
        "once((nb_getval(r,Y),nb_getval(c,Z),writeq(out(Y,Z)),nl)).",
    ], ["out(box(b),box(a))"]),
    "a copy of a part, without a link": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_setval(c,B))).",
        "once((nb_getval(l,left(X)),nb_setarg(1,X,b),nb_getval(c,Z),writeq(out(X,Z)),nl)).",
    ], ["out(box(b),box(a))"]),
    "copies of a growing list": ([
        "once((nb_setval(k,[box(1)]),nb_getval(k,L),nb_setval(k,[box(2)|L]),nb_getval(k,M),"
        "nb_setval(j,M),nb_setval(k,[box(3)|M]))).",
        "once((nb_getval(j,[_,X]),nb_setarg(1,X,y),nb_getval(k,K),nb_getval(j,J),"
        "writeq(out(K,J)),nl)).",
    ], ["out([box(3),box(2),box(1)],[box(2),box(y)])"]),
    "a list that grows while another name has it": ([
        "once((nb_setval(k,[box(1)]),nb_getval(k,L),nb_linkval(old,L),nb_setval(k,[box(2)|L]))).",
        "once((nb_getval(old,[X]),nb_setarg(1,X,y),nb_getval(k,K),nb_getval(old,O),"
        "writeq(out(K,O)),nl)).",
    ], ["out([box(2),box(1)],[box(y)])"]),
    "a part assigned to an argument": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_setval(t,t(0)),nb_getval(t,T),"
        "nb_setarg(1,T,B))).",
        "once((nb_getval(t,t(X)),nb_setarg(1,X,b),nb_getval(l,L),writeq(out(X,L)),nl)).",
    ], ["out(box(b),left(box(a)))"]),
    "the constant of a clause, assigned by a goal that is built": ([
        "once((assertz(p(f(1))),nb_setval(k,0))).",
        "once((p(X),p(Y),G=..[setarg,1,X,2],call(G),p(Z),writeq(out(X,Y,Z)),nl)).",
    ], ["out(f(2),f(1),f(1))"]),
    "seen after much garbage": ([
        "once((nb_setval(l,left(box(a))),nb_getval(l,left(B)),nb_linkval(r,B))).",
        "once((numlist(1,200000,L),length(L,N),nb_setval(len,N))).",
        "once((nb_getval(l,left(X)),nb_setarg(1,X,b),nb_getval(r,Y),writeq(out(Y)),nl)).",
    ], ["out(box(b))"]),
    "an assignment that is never reached": ([
        "once(((true;setarg(1,x(1),2)),!,T=box(a),nb_linkval(a,T),nb_linkval(b,T),"
        "nb_setval(copy,T))).",
        "once((nb_getval(a,Z),nb_setarg(1,Z,new),nb_getval(b,B),nb_getval(copy,C),"
        "writeq(out(B,C)),nl)).",
    ], ["out(box(new),box(a))"]),
    "no assignment before the link": ([
        "once(((true;true),!,T=box(a),nb_linkval(a,T),nb_linkval(b,T),nb_setval(copy,T))).",
        "once((nb_getval(a,Z),nb_setarg(1,Z,new),nb_getval(b,B),nb_getval(copy,C),"
        "writeq(out(B,C)),nl)).",
    ], ["out(box(new),box(a))"]),
    "one box twice within a copy": ([
        "once((X=box(a),nb_setval(v,pair(X,X)))).",
        "once((nb_getval(v,pair(X,_)),nb_setarg(1,X,b),nb_getval(v,V),writeq(out(V)),nl)).",
    ], ["out(pair(box(b),box(b)))"]),
    "two boxes with equal contents": ([
        "once(nb_setval(v,pair(box(a),box(a)))).",
        "once((nb_getval(v,pair(X,_)),nb_setarg(1,X,b),nb_getval(v,V),writeq(out(V)),nl)).",
    ], ["out(pair(box(b),box(a)))"]),
    "two terms of one clause": ([
        "assertz(mk(box(a))).",
        "once((mk(A),mk(B),nb_linkval(a,A),nb_linkval(b,B))).",
        "once((nb_getval(a,X),nb_setarg(1,X,new),nb_getval(b,Y),writeq(out(X,Y)),nl)).",
    ], ["out(box(new),box(a))"]),
    "a cyclic term": ([
        "once((T=c(T,_),nb_setval(a,T),nb_getval(a,X),nb_linkval(b,X))).",
        "once((nb_getval(a,X),nb_setarg(2,X,seen),nb_getval(b,Y),arg(2,Y,Z),arg(1,Y,W),"
        "arg(2,W,U),writeq(out(Z,U)),nl)).",
    ], ["out(seen,seen)"]),
    "a name that is deleted": ([
        "once((nb_setval(a,box(a)),nb_getval(a,B),nb_linkval(b,B))).",
        "nb_delete(a).",
        "once((nb_getval(b,X),nb_setarg(1,X,b),nb_getval(b,Y),writeq(out(Y)),nl)).",
    ], ["out(box(b))"]),
    # Free variables between queries.
    "a free variable of two names": ([
        "once((nb_setval(a,box(_)),nb_getval(a,X),nb_linkval(b,X))).",
        "once((nb_getval(a,box(red)),nb_getval(b,box(Y)),writeq(out(Y)),nl)).",
    ], ["out(red)"]),
    "bound in a query that fails": ([
        "once((nb_setval(a,box(_)),nb_getval(a,X),nb_linkval(b,X))).",
        "once((nb_getval(a,box(red)),fail)).",
        "once((nb_getval(b,box(Y)),writeq(out(Y)),nl)).",
    ], ["out(A)"]),
    "bound in a query that raises": ([
        "once((nb_setval(a,box(_)),nb_getval(a,X),nb_linkval(b,X))).",
        "catch((nb_getval(a,box(red)),throw(ball)),ball,true).",
        "once((nb_getval(b,box(Y)),writeq(out(Y)),nl)).",
    ], ["out(A)"]),
    "a goal that waits": ([
        "once((freeze(X,(writeq(out(woken,X)),nl)),nb_setval(a,box(X)),nb_getval(a,Y),"
        "nb_linkval(b,Y))).",
        "once((nb_getval(b,box(Z)),Z=1)).",
        "once((nb_getval(a,box(Z)),writeq(out(Z)),nl)).",
    ], ["out(woken,1)", "out(A)"]),
    "two values that must differ": ([
        "once((dif(X,Y),nb_setval(v,p(X,Y)),nb_getval(v,V),nb_linkval(w,V))).",
        "once((nb_getval(v,p(A,_)),nb_getval(w,p(_,B)),"
        "(A=B->writeq(out(same));writeq(out(different))),nl)).",
    ], ["out(different)"]),
    # Changes that are taken back.
    "setarg/3 in a branch that fails": ([
        "once((nb_setval(a,box(a)),nb_getval(a,B),nb_linkval(b,B))).",
        "once((nb_getval(a,X),(setarg(1,X,b),fail;true),nb_getval(b,Y),writeq(out(Y)),nl)).",
        "once((nb_getval(a,X),setarg(1,X,c),nb_getval(b,Y),writeq(out(Y)),nl)).",
        "once((nb_getval(b,Y),writeq(out(Y)),nl)).",
    ], ["out(box(a))", "out(box(c))", "out(box(a))"]),
    "b_setval/2 of one term for two names": ([
        "A=box(x),b_setval(p,A),b_setval(q,A),b_getval(p,X),nb_setarg(1,X,y),b_getval(q,Y),"
        "writeq(out(Y)),nl.",
        "catch(b_getval(q,_),error(E,_),(writeq(out(E)),nl)).",
    ], ["out(box(y))", "out(existence_error(variable,q))"]),
    # An older change keeps its place in the order of changes, also when it
    # has restored the content.
    "a later change for good": ([
        "T=box(a),(setarg(1,T,b),setarg(1,T,a),nb_setarg(1,T,c),fail;true),writeq(out(T)),nl.",
        "T=box(a),(nb_setarg(1,T,c),fail;true),writeq(out(T)),nl.",
        "T=box(a),(setarg(1,T,b),setarg(1,T,a),garbage_collect,nb_setarg(1,T,c),fail;true),"
        "writeq(out(T)),nl.",
        "T=box(a),(garbage_collect,nb_setarg(1,T,c),fail;true),writeq(out(T)),nl.",
    ], ["out(box(a))", "out(box(c))", "out(box(a))", "out(box(c))"]),
    # At the prompt a variable is there before the terms in which it stands.
    # So an assignment to an argument leaves the variable that stood there.
    "variables of a query": ([
        "T=f(X,Y),nb_setarg(1,T,a),writeq(out(T,X,Y)),nl.",
        "T=f(X,X),nb_setarg(1,T,a),writeq(out(T,X)),nl.",
        "T=f(X,g(X)),nb_setarg(1,T,a),writeq(out(T,X)),nl.",
        "T=f(X,_),setarg(1,T,a),writeq(out(T,X)),nl.",
        "A=box(X),B=box(X),nb_setarg(1,A,first),writeq(out(A,B)),nl.",
        "G=(A=box(X),B=box(X),nb_setarg(1,A,first),writeq(out(A,B)),nl),call(G).",
    ], ["out(f(a,A),B,A)", "out(f(a,A),A)", "out(f(a,g(A)),A)", "out(f(a,A),a)",
        "out(box(first),box(A))", "out(box(first),box(A))"]),
    "variables of a query for two names": ([
        "A=box(X),B=box(X),nb_linkval(first,A),nb_linkval(second,B).",
        "once((nb_getval(first,A),nb_getval(second,B),nb_setarg(1,A,first),writeq(out(A,B)),nl)).",
        "once((nb_getval(second,B),nb_getval(first,A),nb_setarg(1,B,second),writeq(out(A,B)),nl)).",
    ], ["out(box(first),box(A))", "out(box(first),box(second))"]),
    "variables of a clause": ([
        "assertz((t:-A=box(X),nb_setarg(1,A,first),writeq(out(A,X)),nl)).",
        "t.",
    ], ["out(box(first),first)"]),
    # The terms of a goal that is called are those of the goal.
    "terms of a called goal": ([
        "forall(member(_,[1,2]),"
        "(S=count(0),arg(1,S,C0),C is C0+1,nb_setarg(1,S,C),writeq(out(S)),nl)).",
        r"G=(S=count(0),arg(1,S,C0),C is C0+1,nb_setarg(1,S,C),writeq(out(S)),nl),\+ \+ G,\+ \+ G.",
        "G=(S=count(0),nb_setarg(1,S,1)),call(G),G=(_=Old,_),writeq(out(Old)),nl.",
        "G=(S=count(0),setarg(1,S,1)),call(G),G=(_=Old,_),writeq(out(Old)),nl.",
        "T=count(0),(member(X,[1,2]),nb_setarg(1,T,X),fail;true),writeq(out(T)),nl.",
    ], ["out(count(1))", "out(count(2))", "out(count(1))", "out(count(2))", "out(count(1))",
        "out(count(1))", "out(count(2))"]),
    # What a query asks about waiting variables is about this query.
    "waiting variables of a goal": ([
        "(true;true),!,call_residue_vars(true,R),writeq(out(R)),nl.",
        "(true;setarg(1,x(1),2)),!,call_residue_vars(true,R),writeq(out(R)),nl.",
    ], ["out([])", "out([])"]),
    # An assignment changes terms that were built before anything showed that
    # there would be one.
    "assigned later: a term": ([
        LATE,
        "once((T=pt(1,2),late,put(1,T,5),writeq(out(T)),nl)).",
        "once((S=q(X),T=pt(X,2),put(1,T,5),writeq(out(S,T)),nl)).",
    ], ["out(pt(5,2))", "out(q(5),pt(5,2))"]),
    "assigned later: a free argument": ([
        LATE,
        "once((S=q(X),T=pt(X,2),late,put(1,T,5),writeq(out(S,T)),nl)).",
    ], ["out(q(5),pt(5,2))"]),
    "assigned later: an argument with a value": ([
        LATE,
        "once((S=q(X),T=pt(X,Y),X=1,late,put(1,T,5),Y=X,writeq(out(S,T)),nl)).",
    ], ["out(q(1),pt(5,1))"]),
    "assigned later: a part of two terms": ([
        LATE,
        "once((A=b(0),S=p(A,A),(late,put(1,A,1),writeq(out(S)),nl,fail;writeq(out(S)),nl))).",
    ], ["out(p(b(1),b(1)))", "out(p(b(0),b(0)))"]),
    "assigned later: alternatives": ([
        LATE,
        "once((T=pt(X,Y),X=1,(late,put(1,T,5),Y=2,writeq(out(T)),nl,fail;"
        "Y=3,(put(2,T,g(X)),writeq(out(T)),nl,fail;writeq(out(T)),nl)))).",
    ], ["out(pt(5,2))", "out(pt(1,g(1)))", "out(pt(1,3))"]),
    "assigned later: an alternative that binds": ([
        LATE,
        "once((T=pt(X,Y),(X=1;X=2),late,put(2,T,X),X=2,writeq(out(T,Y)),nl)).",
    ], ["out(pt(2,2),2)"]),
    "assigned later: answers found before": ([
        LATE,
        "once((findall(T,(member(Z,[1,2]),T=pt(Z,_),(Z=2->late;true)),[A|L]),put(1,A,7),"
        "put(2,A,L),writeq(out(A)),nl)).",
    ], ["out(pt(7,[pt(2,A)]))"]),
    "assigned later: a ball": ([
        LATE,
        "once((catch((T=pt(1,_),late,throw(b(T))),b(S),true),put(2,S,3),writeq(out(S,T)),nl)).",
    ], ["out(pt(1,3),A)"]),
    "assigned later: values of global variables": ([
        LATE,
        "once((nb_setval(v,pt(1,2)),nb_getval(v,T),b_setval(w,q(T)),late,put(1,T,5),"
        "nb_getval(v,V),b_getval(w,W),writeq(out(V,W)),nl)).",
    ], ["out(pt(5,2),q(pt(5,2)))"]),
    "assigned later: goals that wait": ([
        LATE,
        "once((freeze(X,put(1,T,9)),T=pt(1,X),dif(X,Y),late,Y=3,(X=3,writeq(out(no)),nl;true),"
        "X=4,writeq(out(T)),nl)).",
    ], ["out(pt(9,4))"]),
    "assigned later: the order of variables": ([
        LATE,
        "once((X=f(A,B,C),compare(O,A,B),compare(P,C,A),late,put(1,g(1),2),compare(Q,A,B),"
        "compare(R,C,A),(O-P==Q-R->S=same;S=changed),put(2,X,3),writeq(out(S,X)),nl)).",
    ], ["out(same,f(A,3,B))"]),
    "assigned later: a cyclic term": ([
        LATE,
        "once((T=f(T,X),late,(put(2,T,a),T=f(U,_),arg(2,U,V),writeq(out(V)),nl,fail;"
        "T=f(U,Y),Y=b,arg(2,U,V),writeq(out(V,X)),nl))).",
    ], ["out(a)", "out(b,b)"]),
    "assigned later: control of a goal that runs": ([
        LATE,
        "once((findall(x,((late,atom(a),fail;true),(atom(b)->true;true)),L),writeq(out(L)),nl)).",
        "once((findall(X,((late,atom(a),fail;true),member(X,[1,2]),!),L),writeq(out(L)),nl)).",
    ], ["out([x])", "out([1])"]),
    "assigned later: a cleanup": ([
        LATE,
        "once((setup_call_cleanup(T=pt(1,2),late,(put(1,T,3),writeq(out(T)),nl)),put(2,T,4),"
        "writeq(out(T)),nl)).",
    ], ["out(pt(3,2))", "out(pt(3,4))"]),
    "assigned later: goals made at run time": ([
        "once((T=pt(1,2),S=q(T),(G=..[setarg,1,T,5],call(G),writeq(out(S)),nl,fail;"
        "H=..[nb_setarg,2,T,6],(call(H),fail;writeq(out(S)),nl)))).",
    ], ["out(q(pt(5,2)))", "out(q(pt(1,6)))"]),
    "assigned later: one constructor after another": ([
        "dynamic(put/3),assertz((late(A):-term_to_atom(C,A),assertz(C))).",
        "once((T=f(g(1),h(2)),T=f(G,H),late('(put(N,T,V):-T=f(_,_),setarg(N,T,V))'),"
        "(put(2,T,G),late('(put(N,T,V):-T=g(_),setarg(N,T,V))'),put(1,G,3),writeq(out(T)),nl,"
        "late('(put(N,T,V):-T=h(_),setarg(N,T,V))'),fail;put(1,H,4),writeq(out(T)),nl))).",
    ], ["out(f(g(3),g(3)))", "out(f(g(1),h(4)))"]),
    "assigned later: a link": ([
        "dynamic(link/2),"
        "assertz((late:-term_to_atom(C,'(link(K,V):-nb_linkval(K,V))'),assertz(C))).",
        "once((X=1,(T=pt(X,g(X)),late,link(v,T),fail;nb_getval(v,V),nb_setarg(1,V,2),"
        "nb_getval(v,W),writeq(out(W)),nl))).",
    ], ["out(pt(2,g(1)))"]),
    "a snapshot saved from an earlier query": ([
        "once((assertz(edition(a)),assertz(edition(b)),db_snapshot(S),nb_setval(saved,S))).",
        "once((retractall(edition(_)),asserta(edition(c)),garbage_collect_clauses,garbage_collect_atoms)).",
        "once((nb_getval(saved,S),findall(X,db_snapshot_call(S,edition(X)),L),writeq(out(L)),nl)).",
        "once((nb_getval(saved,S),db_snapshot_close(S),garbage_collect_clauses)).",
        "once((nb_getval(saved,S),catch(db_snapshot_clause(S,edition(_),true),"
        "error(existence_error(db_snapshot,S),_),writeq(out(closed))),nl,nb_delete(saved))).",
    ], ["out([a,b])", "out(closed)"]),
    "names kept by an unread list": ([
        "once((atom_concat(kept_,sequence,A),nb_setval(seq,[A,A,9]))).",
        "garbage_collect,garbage_collect_atoms.",
        "once((current_atom(K),atom_codes(K,[107,101,112,116,95,115,101,113,117,101,110,99,101]),"
        "nb_getval(seq,[K,K,9]),writeq(out(K)),nl)).",
        "nb_delete(seq).",
    ], ["out(kept_sequence)"]),
    "goals that wait, after much garbage": ([
        "once((freeze(X,(writeq(out(X)),nl)),nb_setval(w,v(X,_)))).",
        "once((numlist(1,50000,L),nb_setval(g,L))).",
        "nb_setval(g,[]).",
        "once((numlist(1,60000,L),nb_setval(g,L))).",
        "once((nb_getval(w,v(X,Y)),Y=X,X=1)).",
        "once((nb_getval(w,v(X,Y)),Y=2,\\+ (X=3,fail),X=Y)).",
    ], ["out(1)", "out(3)", "out(2)"]),
    "assigned later: very many constructors": ([
        "once((numlist(1,50000,L),forall(member(I,L),(atom_concat(f,I,F),T=..[F,a],"
        "G=..[setarg,1,T,b],call(G),arg(1,T,A),A==b)),length(L,N),writeq(out(N)),nl)).",
    ], ["out(50000)"]),
    "assigned later: a very long goal that runs": ([
        LATE,
        "dynamic(long/2),assertz((long(0,true):-!)),"
        "assertz((long(N,(true,G)):-M is N-1,long(M,G))).",
        "once((T=pt(1,2),long(300000,G),call((late,put(1,T,5),G,writeq(out(T)),nl)))).",
    ], ["out(pt(5,2))"]),
    "a list that grows in a global variable": ([
        "once((true;nb_setarg(1,M,b))).",
        "nb_setval(k,[]).",
        "once(forall(between(1,512,_),(nb_getval(k,L),nb_setval(k,[a|L])))).",
        "nb_getval(k,T),length(T,N),writeq(out(N)),nl.",
    ], ["out(512)"]),
    # What a query leaves behind is collected when it ends, if the query was
    # large. Here it also changed a term and left a goal waiting.
    "collected at the end": ([
        "once((nb_setval(k,none),nb_setval(l,none))).",
        "once((T=f(a),freeze(X,true),setarg(1,T,g(b)),copy_term(X,_),nb_setval(l,T),length(_,9000))).",
        "once((nb_getval(k,K),nb_getval(l,L),writeq(out(K,L)),nl)).",
    ], ["out(none,f(g(b)))"]),
    "collected at the end, with a free variable": ([
        "once((nb_setval(k,none),nb_setval(l,none))).",
        "once((T=f(a),nb_setarg(1,T,g(b)),freeze(_,true),nb_setval(k,p(E,E)),E=e,length(_,9000))).",
        "once((nb_getval(k,K),nb_getval(l,L),writeq(out(K,L)),nl)).",
    ], ["out(p(A,A),none)"]),
    # A text that is typed at the prompt goes on until its end. The next goal is behind
    # it, and each text has a name of its own.
    "clauses typed at the prompt": ([
        "[user].",
        "typed(1).",
        "typed(2).",
        "beside(1).",
        ":- dynamic kept/1.",
        "kept(1).",
        ":- prolog_load_context(stream, S), stream_property(S, alias(A)), writeq(out(A)), nl.",
        "end_of_file.",
        "findall(X, typed(X), L), findall(X, kept(X), M), writeq(out(L, M)), nl.",
        "source_file(typed(_), F), predicate_property(typed(_), number_of_clauses(N)),"
        " writeq(out(F, N)), nl.",
    ], ["out(user_input)",
        "out([1,2],[1])",
        "out('user://1',2)"]),
    "a second text typed at the prompt": ([
        "[user].",
        "typed(1).",
        "beside(1).",
        ":- dynamic kept/1.",
        "kept(1).",
        "end_of_file.",
        "[user].",
        "typed(3).",
        "kept(2).",
        "end_of_file.",
        "findall(X, typed(X), L), msort(L, M), findall(X, beside(X), N), findall(X, kept(X), K),"
        " msort(K, J), writeq(out(M, N, J)), nl.",
        "source_file(beside(_), G), writeq(out(G)), nl.",
        "unload_file('user://1').",
        "call(( catch(beside(_), error(E, _), true), writeq(out(E)), nl )).",
        "findall(F, source_file(F), L0), findall(F, ( member(F, L0), sub_atom(F, 0, _, _, user) ),"
        " L), writeq(out(L)), nl.",
    ], ["out([3],[1],[2])",
        "out('user://1')",
        "out(existence_error(procedure,beside/1))",
        "out([])"]),
    "mistakes in a text typed at the prompt": ([
        "consult(user).",
        "foo bar.",
        "right(1).",
        "right(X) :- zork(X).",
        "right(X, Y).",
        ":- fail.",
        ":- atom_length(_, _).",
        "right(2).",
        "end_of_file.",
        "findall(X-B, clause(right(X), B), L), writeq(out(L)), nl.",
    ], ["out([1-true,A-zork(A),2-true])"]),
    "the end of a text that has no last sentence": ([
        "[user].",
        "end(1).",
        "end(2).",
        ":- forall(clause(end(X), true), ( writeq(out(X)), nl )).",
        "end_of_file.",
        "writeq(out(after)), nl.",
    ], ["out(1)",
        "out(2)",
        "out(after)"]),
    "a goal reads what is typed behind it": ([
        "read(X), writeq(out(X)), nl.",
        "answer(1).",
        "get_char(X), get_char(Y), get_char(Z), writeq(out(X, Y, Z)), nl.",
        "ab",
        "read(X), read(Y), writeq(out(X, Y)), nl.",
        "one. two.",
        "read_term(X, [variable_names(V)]), writeq(out(X, V)), nl.",
        "f(A, B,",
        "  A).",
        "read_line_to_string(user_input, L), writeq(out(L)), nl.",
        "the line",
    ], ["out(answer(1))",
        "out(a,b,'\\n')",
        "out(one,two)",
        "out(f(A,B,A),['A'=A,'B'=B])",
        "out(\"the line\")"]),
    "the source of a text typed at the prompt": ([
        "[user].",
        ":- prolog_load_context(source, S), prolog_load_context(module, M), writeq(out(S, M)), nl.",
        ":- source_location(F, _), writeq(out(F)), nl.",
        "theirs(1).",
        "end_of_file.",
        "other:consult(user).",
        ":- prolog_load_context(module, M), writeq(out(M)), nl.",
        "theirs(2).",
        "end_of_file.",
        "[more:user].",
        ":- prolog_load_context(module, M), writeq(out(M)), nl.",
        "theirs(3).",
        "end_of_file.",
        "findall(M-X, ( member(M, [user, other, more]), M:theirs(X) ), L), writeq(out(L)), nl.",
    ], ["out('user://1',user)",
        "out('user://1')",
        "out(other)",
        "out(more)",
        "out([user-1,other-2,more-3])"]),
    "operators belong to the module of the prompt": ([
        "module(foo).",
        "op(700, xfx, qq).",
        "X = (a qq b), X =.. L, writeq(out(L)), nl.",
        "findall(M, ( member(M, [user, foo]), current_op(_, _, M:qq) ), L), writeq(out(L)), nl.",
        "print(out(qq(a, b))), nl.",
        "writeq(out(qq(a, b))), nl.",
        "module(user).",
        "catch(term_to_atom(X, 'a qq b'), error(E, _), true), writeq(out(X, E)), nl.",
        "foo:op(700, xfx, vv), findall(M, ( member(M, [user, foo]), current_op(_, _, M:vv) ), L),"
        " writeq(out(L)), nl.",
    ], ["out([qq,a,b])",
        "out([foo])",
        "out(qq(a,b))",
        "out(qq(a,b))",
        "out(A,syntax_error(operator_expected))",
        "out([user,foo])"]),
    "operators of the prompt's module are used by the goals of the prompt": ([
        "module(foo).",
        "op(700, xfx, k5).",
        "open_string(\"a k5 b. \", S), read(S, X), X =.. L, writeq(out(L)), nl.",
        "assertz((g(X) :- term_to_atom(X, 'a k5 b'))), g(X), X =.. L, writeq(out(L)), nl.",
        "format(\"out(~w,~q,~p)~n\", [k5(a, b), k5(a, b), k5(a, b)]).",
        "with_output_to(string(S), portray_clause(k5(a, b))), writeq(out(S)), nl.",
        "bar:term_to_atom(X, 'a k5 b'), X =.. L, writeq(out(L)), nl.",
        "module(bar).",
        "catch(foo:g(X), error(E, _), true), writeq(out(X, E)), nl.",
        "module(user).",
        "catch(foo:g(X), error(E, _), true), writeq(out(X, E)), nl.",
    ], ["out([k5,a,b])",
        "out(k5(a,b),k5(a,b),k5(a,b))",
        "out(\"k5(a, b).\\n\")",
        "out([k5,a,b])"]),
    "operators given while a text is typed": ([
        "[user].",
        ":- op(700, xfx, rr).",
        "u(a rr b).",
        "end_of_file.",
        "X = (a rr b), X =.. L, writeq(out(L)), nl.",
        "[foo:user].",
        ":- op(700, xfx, tt).",
        "u(a tt b).",
        "end_of_file.",
        "catch(term_to_atom(X, 'a tt b'), error(E, _), true), writeq(out(X, E)), nl.",
        "foo:u(X), X =.. L, writeq(out(L)), nl.",
    ], ["out([rr,a,b])",
        "out(A,syntax_error(operator_expected))",
        "out([tt,a,b])"]),
    "the source module and the module of the prompt": ([
        "'$set_source_module'(Old, foo), op(700, xfx, kk), '$set_source_module'(_, Old),"
        " findall(M, ( member(M, [user, foo]), current_op(_, _, M:kk) ), L), writeq(out(L)), nl.",
        "op(710, xfx, foo:k2), '$set_source_module'(Old, foo), findall(P, current_op(P, _, k2),"
         " L), catch(term_to_atom(X, 'a k2 b'), error(E, _), true), '$set_source_module'(_, Old),"
        " writeq(out(L, X, E)), nl.",
        "'$set_typein_module'(foo), findall(P, current_op(P, _, k2), L), catch(term_to_atom(X, 'a"
         " k2 b'), error(E, _), true), '$set_typein_module'(user), X =.. Y, writeq(out(L, Y, E)),"
        " nl.",
        "'$set_typein_module'(foo), '$set_source_module'(Old, bar), op(700, xfx, k3), findall(M,"
         " ( member(M, [user, foo, bar]), current_op(_, _, M:k3) ), L), '$set_typein_module'(user),"
        " '$set_source_module'(_, Old), writeq(out(L)), nl.",
    ], ["out([user,foo])",
        "out([],A,syntax_error(operator_expected))",
        "out([710],[k2,a,b],A)",
        "out([foo])"]),
    "a goal whose module is a variable": ([
        "assertz(t(1)), assertz(other:t(2)), assertz(more:t(3)).",
        "findall(M-X, ( member(M, [user, other, more]), M:t(X) ), L), writeq(out(L)), nl.",
        "member(M, [user, other]), M:t(X), writeq(out(M, X)), nl, X == 2.",
        "M = lists, once(M:append(_, X, [a])), writeq(out(M, X)), nl.",
        "M = lists, forall(M:append(X, Y, [a]), ( writeq(out(X, Y)), nl )).",
        "M = nosuch, \\+ catch(M:foo, _, fail), writeq(out(M)), nl.",
        "catch(M:t(X), error(E, _), true), writeq(out(M, X, E)), nl.",
        "other:( M = more, M:t(X), t(Y), writeq(out(X, Y)), nl ).",
    ], ["out([user-1,other-2,more-3])",
        "out(user,1)",
        "out(other,2)",
        "out(lists,[a])",
        "out([],[a])",
        "out([a],[])",
        "out(nosuch)",
        "out(A,B,instantiation_error)",
        "out(3,2)"]),
}


def reports(output):
    """The reports, each with its variables renamed in the order of their first occurrence."""
    found = []
    for line in re.findall(r"^(?:\?- |\|: )*(out\(.*\))$", output, re.M):
        names = {}
        found.append(re.sub(r"\b_[G\d]\w*", lambda m: names.setdefault(
            m.group(), chr(ord("A") + len(names))), line))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    parser.add_argument("--swipl")
    parser.add_argument("name", nargs="*")
    args = parser.parse_args()
    command = ([args.swipl, "-q", "--no-tty"] if args.swipl else
               [args.cetta, "--lang", "prolog", "--profile", "swi", "--repl"])
    wrong = 0
    for name, (queries, want) in CASES.items():
        if args.name and name not in args.name:
            continue
        done = subprocess.run(command, input="\n".join(queries) + "\n", text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        got = reports(done.stdout)
        if got != want or done.returncode:
            wrong += 1
            print(f"FAIL: {name}: expected {want}, got {got}, exit {done.returncode}")
    if wrong:
        sys.exit(1)
    print(f"PASS: {len(args.name or CASES)} sessions of several queries"
          + (", as in SWI-Prolog" if args.swipl else ""))


if __name__ == "__main__":
    main()
