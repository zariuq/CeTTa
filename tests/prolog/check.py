"""Source-to-answer checks for CeTTa's native ISO profile. No foreign runtime."""
import os
import select
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CETTA = Path(sys.argv[1]).resolve()
checks = 0


def run(*opts, expected=0, stdin="", output=None):
    global checks
    proc = subprocess.run([CETTA, "--lang", "prolog", *opts], input=stdin,
                          capture_output=True, text=True, timeout=15, env={**os.environ, "PATH": ""})
    if proc.returncode != expected or (output is not None and proc.stdout != output):
        raise AssertionError((opts, proc.returncode, proc.stdout, proc.stderr))
    checks += 1
    return proc


def goal(text, source="", **kwargs):
    return run("--query", text, *(["-e", source] if source else []), **kwargs)


def succeeds(text, source=""):
    assert " ;\n" in goal(text, source).stdout


def fails(text, source=""):
    goal(text, source, expected=1, output="false.\n")


def error(goal_text, formal):
    succeeds(f"catch((({goal_text}),fail),error({formal},_),true).")


def terminal():
    global checks
    if not hasattr(os, "openpty"):
        return
    parent, child = os.openpty()
    try:
        # Ask for one more answer, then return to the prompt. The next
        # sentence must still be available to the reader.
        os.write(parent, b"ancestor(alice,X).   \n;\n\nhalt.\n")
        r = subprocess.run([CETTA, "--lang", "prolog", "--repl", ROOT / "ancestor.pl"],
                           stdin=child, capture_output=True, timeout=10,
                           env={**os.environ, "PATH": ""}, check=True)
        assert r.stdout == b"?- X = bob X = david .\n?- ", r.stdout
        checks += 1
    finally:
        os.close(parent)
        os.close(child)


def control():
    # A reusable reader schema supplies names for one query at a time.
    # Retry must restore the original clause order, including duplicates.
    source = ("p(1,one). p(2,two). p(2,two). root(A,X):-call(p(A),X). "
              "q(X,X,ok). first(P,Q):-call((p(P,Q),!)).")
    all_rows = "X = 1, Y = one ;\nX = 2, Y = two ;\nX = 2, Y = two ;\nfalse.\n"
    run("--repl", "-e", source,
        stdin=("root(2,X).\np(X,Y).\nfirst(P,Q).\nq(f(X),f(a),ok).\n"
               "G= !,call((p(X,Y),G)).\ncall((p(X,Y),call(!))).\np(3,X).\n"),
        output=("X = two ;\nX = two ;\nfalse.\n" + all_rows +
                "P = 1, Q = one ;\nfalse.\nX = a ;\nfalse.\n"
                "G = !, X = 1, Y = one ;\nfalse.\n" + all_rows + "false.\n"))
    run("--profile", "iso", "--query", "ancestor(alice,X).", ROOT / "ancestor.pl",
        output="X = bob ;\nX = david ;\nX = carol ;\nfalse.\n")
    run("--repl", stdin="assertz(f(7)).\nf(X).\nhalt.\n",
        output="true ;\nfalse.\nX = 7 ;\nfalse.\n")
    source = "pick(a). pick(b). pick(b). "
    for cont, result in [("!", "[a]"), ("call(!)", "[a,b,b]"),
                         ("(! -> true ; fail)", "[a,b,b]"),
                         ("(true -> ! ; fail)", "[a]"), ("(fail -> true ; !)", "[a]")]:
        succeeds(f"findall(X,chosen(X),{result}).", source + f"chosen(X) :- pick(X), {cont}.")
    succeeds("findall(X-Y,(pick(X),once(pick(Y))),[a-a,b-a,b-a]).", source)
    succeeds("findall(Y,(pick(X),!,pick(Y)),[a,b,b]).", source)
    succeeds("findall(X,(a(X),b(X)),[a,b,b]).", source + "a(X):-pick(X). b(_).")
    succeeds("findall(X,call(pick,X),[a,b,b]).", source)
    succeeds("Z= !,findall(X,call((pick(X),Z)),[a]).", source)
    succeeds("findall(X,call((Z= !,pick(X),Z)),[a,b,b]).", source)
    succeeds("catch((fail,3),error(type_error(callable,(fail,3)),_),true).")
    succeeds("catch(catch(throw(oops),oops,(fail,3)),error(type_error(callable,(fail,3)),_),true).")
    succeeds("catch(_,error(instantiation_error,_),Caught=yes),Caught==yes.")
    succeeds("catch((throw(g),fail),g,true).")
    succeeds("findall(X,w(X),[a,b]).", "w(X):-(true;X=b),(true->true), (var(X)->X=a;true).")
    succeeds("findall(Y,key(k(f(a)),Y),[one,two,three]).",
             "key(k(f(a)),one). key(k(f(b)),other). key(k(f(_)),two). key(_,three).")
    succeeds("findall(Y,key(k(f(X)),Y),[one,other,two,three]).",
             "key(k(f(a)),one). key(k(f(b)),other). key(k(f(_)),two). key(_,three).")
    succeeds("findall(X,r(X),[a,b]).", "r(X) :- (X=a;X=b), Y=f(X), Y=f(X).")
    handlers = ("alias(X,Y):-catch((Z=W,Z=a),_,fail),X=Z,Y=W. "
                "cycles(X):-catch((A=f(A),A=z),_,fail),X=A. "
                "go(X,Y):-catch((K=old,throw(pair(X,A,A))),pair(B,U,V),"
                "(var(K),U==V,U\\==A)),Y=B. "
                "keep(X):-catch((Y=lost,throw(note(Y))),note(X),var(Y)). ")
    succeeds("alias(X,Y),X==a,Y==a.", handlers)
    fails("cycles(_).", handlers)
    succeeds("go(f(X),f(Y)),var(X),var(Y),X\\==Y,keep(lost).", handlers)
    succeeds("catch((catch(throw(a),a,throw(b)),fail),b,true).")
    succeeds("catch(findall(V,(p(V),assertz(seen(V)),"
             "(V==b->throw(stop(V));true)),List),stop(At),(var(List),var(V),At==b)),"
             "findall(S,seen(S),[a,b]).",":- dynamic(seen/1). p(a). p(b). p(c).")
    succeeds("B=[Y|B],catch(atom_length(B,2),error(type_error(atom,C),_),"
             "(C=[U|C],U\\==Y,cyclic_term_check(C))).",
             "cyclic_term_check(X):- \\+ acyclic_term(X).")
    succeeds("atom_codes(A,[97,0,955,128512]),atom_chars(A,[a,N,'λ','😀']),"
             "char_code(N,0),atom_length(A,4),atom_codes(A,[97|T]),T==[0,955,128512].")
    fails("atom_chars(ab,[X,X]).")
    succeeds("findall(X,(p(X),atom_length(tag,3)),[a,b,b]),"
             "findall(X,(p(X),atom_length(tag,4)),[]).","p(a). p(b). p(b).")
    succeeds("catch((X=bad,throw(ball(X))),ball(Y),(var(X),Y=bad)).")
    succeeds("catch(catch(throw(ball(4)),other,fail),ball(N),N=4).")
    error("call((fail,3))", "type_error(callable,(fail,3))")
    error("throw(_)", "instantiation_error")
    assert "error(system_error,uncaught(ball))" in goal("catch(true,_,fail),throw(ball).",expected=2).stderr
    succeeds("catch((catch(true,_,fail),throw(ball)),ball,true).")
    for q in ["p.", r"\+ p.", "findall(a,p,X)."]:
        r = run("--fuel", "50", "--query", q, "-e", "p:-p. p.", expected=3, output="")
        assert r.stderr == "pending\n"


def long_branches():
    walk = ("walk(0,A,A):- !. walk(N,A,B):-M is N-1,K is A+1,walk(M,K,B). "
            "pick(a). pick(b). "
            "first(X):-pick(X),walk(16000,0,16000),!. ")
    succeeds("findall(X-V,(pick(X),walk(16000,0,V)),[a-16000,b-16000]).", walk)
    succeeds("findall(X,first(X),[a]).", walk)
    succeeds("catch((walk(16000,0,V),throw(hit(V))),hit(Seen),(var(V),Seen==16000)).", walk)
    succeeds("T=f(Y),findall(P,(P=T,Y=b,walk(16000,0,16000)),[f(b)]),var(Y),T=f(Z),Y==Z.",walk)
    succeeds("((X=f(X,Y),Y=old,walk(16000,0,16000),X==f(X,old),fail);var(X),var(Y)).",walk)
    succeeds("findall(A-B,(pick(A),catch((B=A,walk(16000,0,16000),throw(ok)),"
             "ok,(var(B),B=yes))),[a-yes,b-yes]).", walk)
    succeeds("findall(K-L,bagof(V,(pick(K),walk(16000,0,V)),L),[a-[16000],b-[16000]]).",walk)
    succeeds(r"\+ (walk(16000,0,V),fail),var(V).",walk)
    succeeds("findall(X-Y,(pick(X),walk(16000,0,N),N=16000,pick(Y)),[a-a,a-b,b-a,b-b]).",walk)
    succeeds("findall(X,(T=pair(A,A),pick(X),A=X,walk(16000,0,16000),T==pair(X,X)),"
             "[a,b]),var(T),var(A).", walk)
    succeeds("findall(X,(pick(X),catch((walk(16000,0,_),"
             "catch(throw(stop),other,fail)),stop,true)),[a,b]).",walk)
    succeeds("findall(X,(pick(X),catch((Y=f(Y),walk(16000,0,N),throw(pair(Y,N))),"
             "pair(W,16000),(var(Y),W==f(W)))),[a,b]).",walk)
    succeeds("assertz(active(a)),assertz(active(b)),findall(X,(active(X),"
             "retractall(active(_)),walk(16000,0,16000)),[a,b]).",walk)
    succeeds("catch((walk(16000,0,N),(N=16000->true;fail)),_,fail),N=16000.",walk)

    # Collect under one live alternative in compiled clauses. Its retry
    # reads back unbound what the failed branch bound: directly, through a
    # binding older than the alternative, as its only clause input, or
    # just after an earlier collection. It finds its own terms with their
    # sharing and distinct variables unchanged, also after output or a
    # nested transfer has let a tail loop drop the older frames.
    retry = ("binds(V):-V=1,walk(40000,0,40000),fail. binds(_). "
             "nested:-X=f(Y),binds(Y),var(Y),X=f(Z),var(Z). "
             "answer:-findall(_,true,[V]),binds(V),var(V). "
             "alias:-A=_,B=_,(A=B,walk(40000,0,40000),fail;true),A\\==B. "
             "second:-(walk(40000,0,N),N=:=0;N=alt),N==alt. "
             "sharing:-T=f(X,_,X),(walk(40000,0,_),fail;true),T=f(A,B,C),"
             "A==C,A\\==B,var(A),var(B). "
             "made(X):-X=f(_). bound(X):-X=f(1). "
             "earlier:-made(X),(bound(X),walk(40000,0,40000),fail;X=f(V),var(V)). "
             "last(W):-W=1,walk(40000,0,40000),fail. last(W):-var(W). tail:-X=_,last(X). "
             "spin([],_). spin([_|L],K):-functor(_,f,K),spin(L,K). "
             "mk(0,[]):-!. mk(N,[a|L]):-M is N-1,mk(M,L). "
             "late(N,K):-mk(N,L),V=_,(spin(L,K),V=1,spin(L,K),fail;var(V)). "
             "late:-late(40,2000),late(40,5000),late(120,2000). "
             "down(0):-!,fail. down(N):-M is N-1,down(M). "
             "printed:-X=g(Y),(write(user_error,X),down(20000);var(Y),Y=1,X==g(1)). "
             "inner:-(walk(40000,0,_),fail;true). "
             "crossed:-X=g(Y),(inner,down(200000);var(Y),Y=1,X==g(1)). ")
    for name in ["nested", "answer", "alias", "second", "sharing", "earlier", "tail", "late",
                 "printed", "crossed"]:
        succeeds(name + ".", walk + retry)

    # Collect under several live alternatives at once. Retried newest first
    # after further allocation and collection, each alternative finds its
    # own terms with their sharing and unbound variables: nested
    # disjunctions, clause alternatives with clauses left, a cut through
    # several of them, negation, a control goal entered under pressure, and
    # dynamic clauses retracted in between.
    # An older retry reads a variable bound since its own mark as unbound,
    # also when it was saved after a long binding history on a deep stack.
    several = ("one(a). one(a). one(a). "
               ":- dynamic(cnt/1). cnt(0). inc:-retract(cnt(N)),M is N+1,assertz(cnt(M)). "
               "lv1(A):-(lv2(A);A=f(X),var(X)). "
               "lv2(A):-B=g(A,A),(lv3(B);B=g(f(X),f(Y)),X==Y,var(X),"
               "walk(40000,0,40000),fail). "
               "lv3(B):-C=h(B),walk(40000,0,40000),C=h(g(f(X),f(Y))),X==Y,var(X),"
               "walk(40000,0,40000),fail. "
               "three:-lv1(f(_)). "
               "leaf:-one(a),one(a),one(a),walk(20000,0,20000),inc,fail. "
               "leaves:-(leaf;cnt(27)). "
               "inner:-one(a),(one(a),walk(40000,0,40000),!;fail). "
               "cutting:-(one(a),inner,inc,fail;cnt(3)). "
               "nb(X):-walk(40000,0,40000),X==b. "
               "negation:-(one(a),\\+nb(z),inc,fail;cnt(3)). "
               "big:-functor(A,f,60000),functor(B,f,60000),functor(C,f,60000),"
               "functor(D,f,60000),functor(E,f,60000),functor(F,f,60000),"
               "functor(G,f,60000),functor(H,f,60000),A\\==B,C\\==D,E\\==F,G\\==H. "
               "control:-T=t(_),(one(a),(big,\\+fail,call(arg,1,T,V),var(V),inc,fail;true),"
               "fail;cnt(3)). "
               "mk(0,[]):-!. mk(N,[x|T]):-M is N-1,mk(M,T). "
               "kept:-mk(5,L),walk(40000,0,40000),L=[x|_],fail. "
               "bs1(A):-(bs2(A);var(A)). bs2(A):-A=1,(kept;A==1,inc),fail. "
               "older:-bs1(A),var(A),cnt(1). "
               "cl(1). cl(2). cl(3). "
               "work(0):-!. work(N):-T=f(N,[N,N,g(N)]),arg(1,T,M),M>0,K is M-1,work(K). "
               "ordered:-cl(X),cl(Y),cl(Z),(work(60000),fail;true),"
               "X+Y+Z>=8,!,X==2,Y==3,Z==3. "
               ":- dynamic(dk/1). dk(a). dk(a). dk(a). :- dynamic(junk/1). "
               "fill(0):-!. fill(N):-assertz(junk(N)),M is N-1,fill(M). "
               ":- fill(400). "
               "clauses:-dk(a),dk(a),(retract(junk(_)),fail;true),work(60000),inc,fail. "
               "clauses:-cnt(9). "
               "deep(0):-!. deep(N):-M is N-1,deep(M),true. "
               "sa1(A):-(sa2(A);var(A),walk(20000,0,20000),A=c). sa2(A):-(sa3(A);A=b,fail). "
               "sa3(A):-walk(40000,0,40000),A=a,fail. "
               "stale:-deep(20000),mk(300,_),sa1(A),A==c. ")
    for name in ["three", "leaves", "cutting", "negation", "control", "older", "clauses",
                 "stale", "ordered"]:
        succeeds(name + ".", walk + several)

    # A unique outer clause can lead to two successful inner clauses.
    # Both proof order and duplicate results survive the return chain.
    guarded = ("fib(N,V):-N=<1,V=N. "
               "fib(N,V):-N>1,A is N-1,fib(A,X),B is N-2,fib(B,Y),V is X+Y. "
               "asc(N,V):-N>0,M is N-1,asc(M,X),V is X+1. "
               "asc(N,V):-N=<0,V=1. asc(N,V):-N=:=0,2=V. "
               "pairs(N,V):-N>0,M is N-1,pairs(M,X),pairs(M,Y),V is X+Y. "
               "pairs(N,V):-N=:=0,V=1. pairs(N,V):-N=:=0,V=2. ")
    succeeds("fib(21,10946),fib(1.0,1.0),fib(0+1,V),V==0+1.", guarded)
    fails("fib(2,1.0).", guarded)
    succeeds("catch((fib(_,_),fail),error(instantiation_error,_),true).", guarded)
    succeeds("findall(X,asc(9000,X),[9001,9002]),findall(Y,pairs(1,Y),[2,3,3,4]).", guarded)
    succeeds("asc(12000,X),X==12002.", guarded)
    # A fresh result must still unify at the outer boundary. Repeated
    # variables and an observable write before a comparison remain visible.
    succeeds("findall(X,(step(2,X),step(X,X)),[1]).",
             "step(N,N):-N=<1. step(N,X):-N>1,M is N-1,step(M,X).")
    succeeds("choice(1,1),seen(a).", ":- dynamic seen/1. "
             "choice(N,X):-assertz(seen(a)),N<0,X=0. choice(N,X):-N>=0,X=N.")

    # Constructing the first output may expose only part of the head.
    # Caller variables remain older than the fresh holes of later outputs.
    shapes = ("shape(f(A),X,g(B,X),Y,h(C),row(A,B,C,Y)). "
              "link(f(A),B,g(C),B,p(A,B,C)). ")
    succeeds("shape(F,X,G,Y,H,row(A,B,C,D)), F==f(A),G==g(B,X),H==h(C),"
             "A@<B,B@<C,X@<A,Y@<A,Y==D,X=first,Y=second,walk(16000,0,16000),"
             "A@<B,B@<C,G==g(B,first),D==second.", walk + shapes)
    succeeds("link(F,X,G,h(X),L),F=f(A),G=g(C),X=h(X),L==p(A,X,C),A\\==C.", shapes)
    succeeds("T=box(A,X),assertz((shared_head(T,X,T,Y,Y):-X=Y)),"
             "shared_head(P,V,Q,W,z),P==Q,P=box(U,K),K==V,U\\==A,W==z.")

    # Multiple groups, a repeated witness, and an effect before capture.
    groups = ("row(b,2). row(a,3). row(a,1). row(a,3). "
              "shared(g(X),pair(X,X,V)). shared(g(Y),pair(Y,Y,W)). ")
    succeeds("findall(K-L,bagof(X,row(K,X),L),[a-[3,1,3],b-[2]]).", groups)
    succeeds("findall(K-L,setof(X,row(K,X),L),[a-[1,3],b-[2]]).", groups)
    succeeds("bagof(X,shared(K,X),[pair(A,A,U),pair(A,A,V)]),K==g(A),U\\==V.", groups)
    succeeds("findall(X,(row(_,X),assertz(seen(X))),[2,3,1,3]),"
             "findall(V,seen(V),[2,3,1,3]).", ":- dynamic(seen/1). " + groups)
    succeeds("findall(L,(bagof(X,row(_,X),L),!),[[3,1,3]]).", groups)
    succeeds("setof(T,(T=f(T);T=f(T);T=a),[a,C]),C==f(C).")
    succeeds("A=f(B),B=g(A,U),findall(A,true,[T]),T=f(g(T,V)),U\\==V.")
    fails("bagof(X,(row(_,X),fail),[]).", groups)

    # The binary operations after the recursive call must still see
    # their original arguments when the collector moves the continuation.
    ops = ("check(X,T):-walk(16000,0,N), X=pair(N,Y), copy_term(X,T), "
           "T\\==X, T=pair(N,Z), Y\\==Z, Y\\=oops, X==pair(N,Y). "
           "fresh(X,T):-walk(16000,0,N), X=pair(N,Y), copy_term(X,T), "
           "T\\==X, T=pair(N,Z), Y\\==Z, Y=a, Z=b, X==pair(N,a), "
           "unify_with_occurs_check(T,pair(16000,b)). ")
    succeeds("fresh(X,T),X==pair(16000,a),T==pair(16000,b).", walk + ops)
    fails("check(X,T).", walk + ops)
    succeeds("call('=',X,t(A,A)),call(copy_term,X,T),T=t(B,B),A\\==B, "
             "call('==',X,t(A,A)), \\+call(unify_with_occurs_check,A,k(A)).")

    # Move a live result between collections, both with and without a
    # handler. The generator produces two independent copies of a cycle.
    succeeds("X=f(X,Y),A=X,walk(16000,0,16000),"
             "findall(pair(A,Y),pick(_),[pair(T,U),pair(V,W)]),"
             "walk(16000,0,16000),T==f(T,U),V==f(V,W),U\\==W,U\\==Y,"
             "catch((walk(16000,0,16000),Y=bad,throw(ball(A))),"
             "ball(B),(var(Y),B==f(B,bad))),walk(16000,0,16000),X==f(A,Y).",walk)
    # A query may still refer to constants of a retired clause when the
    # database is rebuilt. The copy must survive further heap collections.
    churn = (":- dynamic(saved/2). saved(a,pair(42,[one,two])). "
             "churn(0):-!. churn(N):-assertz(tmp(N)),retract(tmp(N)),"
             "M is N-1,churn(M). ")
    succeeds("saved(K,V),copy_term(V,C),walk(16000,0,16000),"
             "retractall(saved(_,_)),churn(600),walk(20000,0,20000),"
             "K==a,V==pair(42,[one,two]),V==C,\\+saved(_,_).",walk+churn)
    succeeds("findall(K-V,(saved(K,V),walk(16000,0,16000)),Rows),"
             "walk(16000,0,16000),Rows==[a-pair(42,[one,two])],"
             "saved(a,pair(42,[one,two])).",walk+churn)


def stored_clauses():
    # The meaning of the call can change after the caller was compiled.
    succeeds("findall(Y,ask(Y),[box(a)]),asserta((entry(_,first):-!)),"
             "findall(Y,ask(Y),[first]),abolish(entry/2),"
             "assertz(entry(a,t)),assertz(entry(a,t)),findall(Y,ask(Y),[t,t]).",
             ":- dynamic(entry/2). entry(X,box(X)). ask(Y):-entry(a,Y).")
    # An inner cut or throw must leave the outer alternatives intact.
    succeeds("findall(X,exposed(X),[right,after]),findall(X,moved(X),[a,b]).",
             "sole(f(X),Y):-!,Y=X. exposed(X):- (A=left;A=right),sole(f(A),X),X==right. "
             "exposed(after). moved(X):- (X=a;X=b),catch(single(X),foo(X),true). "
             "single(A):-throw(foo(A)).")
    succeeds(r"findall(X,pairs(X),[ok]),\+differ(_,_),findall(X,eq(2,X),[yes]).",
             r"pairs(ok):-X=f(X,Y),Y=3,Z=f(Z,3),X==Z,X\==f(X,1). "
             "differ(A,B):-A==B. eq(V,yes):-V==2.")
    # Keep an older read open through several rebuilds. The second old
    # row can be erased and reinserted with identical text but a new birth.
    source = (":- dynamic([row/2,tmp/1]). row(k,a). row(k,b). row(k,b). row(_,c). row(z,d). "
              "churn(0):-!. churn(N):-assertz(tmp(N)),retract(tmp(N)),M is N-1,churn(M). "
              "update(a):-!,once(retract(row(k,b))),assertz(row(k,b)),churn(1800). update(_). ")
    for read in ["row(k,X)", "clause(row(k,X),true)"]:
        succeeds(f"findall(X,({read},update(X)),[a,b,b,c]),"
                 "findall(X,row(k,X),[a,b,c,b]).", source)
    succeeds("findall(X,(retract(row(k,X)),update(X)),[a,b,b,c]),"
             "findall(X,row(k,X),[b]),row(z,d).", source)
    # Variables before or at the distinguishing part admit a match.
    # Removing a duplicate and adding a new front leave active reads intact.
    nested = source + (
        ":- dynamic(slot/2). slot(box(_,tag(2)),first). slot(_,any). "
        "slot(box(_,tag(3)),other). slot(box(_,tag(2)),first). "
        "slot(box(a,_),middle). slot(box(_,tag(_)),last). slot(leaf,short). "
        "revise(first):-!,once(retract(slot(_,first))),"
        "asserta(slot(box(_,tag(2)),front)),churn(1400). revise(_).")
    for read in ["slot(box(a,tag(2)),X)", "clause(slot(box(a,tag(2)),X),true)"]:
        succeeds(f"findall(X,({read},revise(X)),[first,any,first,middle,last]),"
                 "findall(X,slot(box(a,tag(2)),X),[front,front,any,middle,last]),"
                 "findall(X,slot(leaf,X),[any,short]).", nested)
    succeeds("findall(X,slot(box(b,_),X),[first,any,other,first,last]),"
             "findall(X,slot(box(b,tag(2.0)),X),[any,last]),"
             "U=tag(U),findall(X,slot(box(b,U),X),[any,last]).", nested)
    succeeds("abolish(slot/2),assertz(slot(different,x)),slot(different,x).", nested)
    # Equal shapes can have different sharing. A cyclic question can
    # match an open head even when every closed candidate is finite.
    shapes = source + (
        ":- dynamic(shape/2). tower(0,X,X):-!. "
        "tower(N,X,[s,T]):-M is N-1,tower(M,X,T). "
        "dag(0,X,X):-!. dag(N,X,p(T,T)):-M is N-1,dag(M,X,T). "
        "test(ok):-tower(480,a,A),tower(480,b,B),tower(480,_,T),"
        "assertz(shape(A,a)),asserta(shape(T,open)),assertz(shape(B,b)),"
        "assertz(shape(A,a)),assertz(shape([s,_],any)),churn(750),"
        "findall(V,shape(B,V),[open,b,any]),"
        "findall(V,clause(shape(A,V),true),[open,a,a,any]),"
        "findall(V,shape(T,V),[open,a,b,a,any]),"
        "C=[s,C], findall(V,shape(C,V),[open,any]),"
        "dag(42,x,D),dag(41,x,L),dag(41,x,R),"
        "assertz(shape(p(L,R),pair)),assertz(shape(p(y,z),short)),"
        "findall(V,shape(D,V),[pair]).")
    succeeds("test(X).", shapes)
    # A running dynamic rule keeps its constants and body even after
    # abolish, including a choice in the middle of the compiled rule.
    succeeds("assertz((d(node(f(a)),V):-((V=1;V=2),abolish(d/2),churn(1500),V>0))),"
             "findall(X-V,d(X,V),[node(f(a))-1,node(f(a))-2]),\\+current_predicate(d/2).",source)
    succeeds("row(k,X),!,churn(800),catch((churn(800),throw(X)),a,true),"
             "churn(800),X==a,row(k,b).",source)
    succeeds("assertz(tmp(0)),repeat,retract(tmp(N)),M is N+1,assertz(tmp(M)),"
             "M=:=4000,!,tmp(4000).", source)
    # Permissive load order can make an existing static definition dynamic.
    succeeds("retract(v(a)),churn(1400),findall(X,v(X),[b]),abolish(v/1),"
             "asserta(v(c)),churn(1400),v(c).",source+"v(a). v(b). :- dynamic(v/1).")
    # A committed guard can end in success or failure. A later
    # assignment sees the bindings and effects of just that branch.
    guards = (":- dynamic(saved/1). saved(3). "
              "get(N,V):-I is N+1,!, (retract(saved(I))->true;true), J is I+N,V=J. "
              "test(N,V):-I is N+1, (compare(<,I,4)->true;true), J is I+N,V=J. "
              "choice(X):- (true -> (X=1;X=2) ; fail), Y is X+3,Y>3. "
              "introduced(X):- (between_value(X)->true;X=3), X is 3. between_value(2). "
              "dup(X):- (X=1;X=2), call((assertz(saved(X)),true)).")
    succeeds("get(2,5),get(2,5),test(2,5),test(8,17),"
             "findall(X,choice(X),[1,2]),\\+introduced(_),"
             "findall(X,dup(X),[1,2]),findall(X,saved(X),[1,2]).", guards)


def collections():
    q = "q(a,2). q(a,1). q(a,2). q(b,3). q(c,4). "
    # Outer output survives inner retries, rejection of the first group
    # and commitment to a group that still has alternatives.
    succeeds("findall(K-B,bagof(X,q(K,X),B),[a-[2,1,2],b-[3],c-[4]]).", q)
    succeeds("findall(K,bagof(X,q(K,X),[_]),[b,c]).", q)
    succeeds("findall(S-K,(sub_atom(abc,_,1,_,S),bagof(X,q(K,X),[_])),"
             "[a-b,a-c,b-b,b-c,c-b,c-c]).", q)
    succeeds("findall(P-X,(atom_concat(P,_,ab),clause(q(a,X),true)),"
             "[''-2,''-1,''-2,a-2,a-1,a-2,ab-2,ab-1,ab-2]).",":- dynamic(q/2). "+q)
    succeeds("findall(B,(setof(X,q(_,X),B),!),[[1,2]]).", q)
    succeeds("findall(K-L,(bagof(X,q(K,X),_),"
             "once(setof(Y,q(_,Y),L))),[a-[1,2],b-[1,2],c-[1,2]]).", q)
    succeeds("findall(K-L,(bagof(X,q(K,X),_),catch(findall(Y,(Y=bad;throw(out)),_),"
             "out,findall(V,q(K,V),L))),[a-[2,1,2],b-[3],c-[4]]).", q)
    succeeds("catch((bagof(X,q(K,X),B),throw(B)),L,(var(K),var(B),L==[2,1,2])),"
             "setof(X,K^q(K,X),[1,2,3,4]).", q)
    loop = ("loop(0):-!. loop(N):-once(bagof(X,q(K,X),L)),K=a,L=[2,1,2],"
            "catch(findall(Y,(Y=a;throw(stop)),_),stop,true),"
            "M is N-1,loop(M).")
    succeeds("findall(N,(q(b,N),loop(6000)),[3]).",q+loop)


def terms():
    # Force repeated relocations while the continuation and the
    # projection share a cycle. The second query closes another edge
    # after relocation, then crosses into an ordinary atom operation.
    with tempfile.TemporaryDirectory() as work:
        chain = Path(work) / "chain.pl"
        chain.write_text("".join(f"edge({i},{i + 1}).\n" for i in range(12000)) +
                         "walk(12000,T,T). walk(I,T,K):-edge(I,J),walk(J,T,K).\n"
                         "along(12000,ctx(A,_,U)):- U=A,atom_length(foo,3).\n"
                         "along(I,T):- edge(I,J),along(J,T).\n"
                         "cycle(X,Y,U):-X=f(B), B=g(X,U), walk(0,X,Y).\n"
                         "link(X,B,U):-X=f(B), B=g(X,U), along(0,ctx(X,B,U)).\n")
        run("--repl", chain, stdin="cycle(X,Y,U).\nlink(X,B,U).\n",
            output=("X = f(g(...,U)), Y = f(g(...,U)) ;\nfalse.\n"
                    "X = f(g(...,...)), B = g(f(...),f(...)), U = f(g(...,...)) ;\nfalse.\n"))

    # First repeated constructors and lexical names are observable
    # even when a different unfolding would denote the same tree.
    goal("A=f(B),B=g(A,U),copy_term(A,T),term_variables(T,[Q]).",
         output="A = f(g(...,U)), B = g(f(...),U), T = f(g(...,Q)) ;\nfalse.\n")
    goal("A=f(B,A),B=h(A,C),arg(2,A,T).",
         output="A = f(h(...,C),...), B = h(f(...,...),C), T = f(h(...,C),...) ;\nfalse.\n")
    goal("A=g(A,B,C,h(C,B)),B=..[f,A,X].",
         output="A = g(...,f(...,X),C,h(C,f(...,X))), B = f(g(...,...,C,h(C,...)),X) ;\nfalse.\n")
    goal("A=[X|A],term_variables(A,[A|T]).",
         output="A = [...|...], X = [...|...], T = [] ;\nfalse.\n")
    goal("X=f(B),B=g(X,U),term_variables(B,T),atom_length(a,1).",
         output="X = f(g(...,U)), B = g(f(...),U), T = [U] ;\nfalse.\n")
    err = goal("X=f(Y),arg([Y|t],X,Z).", expected=2, output="")
    assert err.stderr == "ERROR: error(type_error(integer,'.'(Y,t)),/(arg,3))\n"
    err = goal("X=f(B),B=g(X,U),functor(Z,a,X).", expected=2, output="")
    assert err.stderr == "ERROR: error(type_error(integer,f(g(...,U))),/(functor,3))\n"
    succeeds("X=f(X),Y=f(Y), X==Y, copy_term(X,Z), Z==X.")
    succeeds("grow(X,X),X==f(X).", "grow(Y,f(Y)).")
    succeeds("findall(X,p(X,X),[b]), findall(X-Y,p(X,Y),[a-b,b-b]).",
             "p(X,Y):-q(Y,X). q(b,a). q(b,b).")
    succeeds("run(30000,X),X==0.", "run(0,0):- !. run(N,X):-M is N-1, run(M,X).")
    succeeds("once(call(go)),once(call(go)).", "go:-v(X),var(X). v(_).")
    succeeds("shape(F,c,a,K,d),F==f(a,h(c)),K==k(a,c,d).",
             "shape(f(A,h(B)),B,A,k(A,B,C),C).")
    succeeds("findall(W,same(pair(a,c),W),[b]).",
             "same(pair(A,A),A). same(pair(X,Y),b):-X=a,Y=c.")
    succeeds("ordered(F,X,Y),F=pair(A,B),X@<Y,Y@<A,A@<B.", "ordered(pair(A,B),X,Y).")
    succeeds("findall(X-Y,bind(X,Y),[1-a,1-b,2-a,2-b]).",
             "choose(a). choose(b). bind(X,Y):-(X=1;X=2),choose(Y).")
    succeeds("assertz((h(X,g(X,Y)):-k(Y,X))),clause(h(a,T),B),"
             "T=g(a,Z),B==k(Z,a),var(Z),retract((h(a,g(a,b)):-k(b,a))).")
    # A proof chain can be presented in either direction. A retry must
    # undo the entire assignment, including the shared free premise P.
    xs = [f"X{i}" for i in range(32)]
    images = ["base(P)"] + [f"step(P,{x})" for x in xs[:-1]]
    def row(fields):
        return "proof(" + ",".join(fields) + ")"
    for order in (1, -1):
        left, right = row(xs[::order]), row(images[::order])
        cyclic = row((["base(X31)"] + images[1:])[::order])
        succeeds(f"unify_with_occurs_check({left},{right}),"
                 "X31==step(P,X30),X0==base(P),var(P).")
        succeeds(f"(unify_with_occurs_check({right},{left}),P=a,fail;"
                 "var(P),var(X0),var(X15),var(X31)).")
        succeeds(f"Saved=pair(X0,X31),(unify_with_occurs_check({left},{right}),"
                 "Saved==pair(base(P),step(P,X30)),fail;"
                 "Saved==pair(X0,X31),var(X0),var(X31),var(P)).")
        succeeds(f"Saved=pair(X0,X31),unify_with_occurs_check({right},{left}),"
                 "Saved==pair(base(P),step(P,X30)),var(P).")
        fails(f"P=via(Z),Z=back(X31),unify_with_occurs_check({left},{right}).")
        fails(f"X0=occupied,unify_with_occurs_check({right},{left}).")
        fails(f"unify_with_occurs_check({left},{cyclic}).")
        succeeds(f"{left}={cyclic},\\+ acyclic_term(X31).")
    # Repeated targets must agree, and an older edge can close a cycle.
    fails(f"unify_with_occurs_check({row(xs + ['X0'])},{row(images + ['other'])}).")
    fails(f"P=back(X31),unify_with_occurs_check({row(xs)},{row(images)}).")
    # Alias a free list end across a discarded alternative. On retry the
    # tail is free again and still precedes every newly introduced name.
    succeeds("findall(T,(segment(L,T),repeat_join(1024,L,T),"
             "(T=[a],L=[h,a];T=[b],L=[h,b])),[[a],[b]]).",
             "segment([h|T],T). repeat_join(0,_,_):-!. "
             "repeat_join(N,L,T):- (discard(_),fail;true), "
             "tie(pair([h|U],U),pair(L,T)), T==U, var(T), T@<V, "
             "M is N-1,repeat_join(M,L,T). discard(_). tie(X,X).")

    fails("unify_with_occurs_check(X,f(X)).")
    # A cycle through a collected answer, closed after a rational term was built.
    fails("findall(V,true,L), Z=f(Z), unify_with_occurs_check(L,[g(L)]).")
    succeeds("findall(V,true,L), Z=f(Z), L=[g(L)], L=[g(M)], M==L.")
    # A refused write in the same =/2 call keeps the frames an earlier write admitted.
    succeeds("p1(_).", "p1(X) :- f(X,A) = f(h(A,C),g(A)), \\+ unify_with_occurs_check(C,k(X)).")
    succeeds("p2(_).", "p2(X) :- f(X,A) = f(h(A,C),g(A)), C = k(X), \\+ acyclic_term(C).")
    fails("X=f(X), acyclic_term(X).")
    succeeds("unify_with_occurs_check(X,f(Y)), Y=ok, X==f(ok).")
    succeeds("subsumes_term(f(X,Y),f(A,A)), var(X),var(Y),var(A).")
    fails("subsumes_term(f(X,X),f(_,_)).")
    succeeds("term_variables(f(X,Y,X),[A,B]), A==X,B==Y.")
    succeeds("X=..[foo,a,Y],arg(2,X,b),functor(X,foo,2),Y=b.")
    succeeds("sort([f(a),b,a,1.0,1,1],[1.0,1,a,b,f(a)]).")
    succeeds("char_code(Z,0),atom_codes(A,[97,0]),atom_codes(B,[97,0,98]),"
             "sort([b,aa,A,Z,'',B,a,A],['',Z,a,A,B,aa,b]).")
    succeeds("char_code(Z,0),functor(T,Z,1),T@<a(_),compare(<,Z,a),"
             "keysort([a-1,Z-2,''-3],[''-3,Z-2,a-1]).")
    succeeds("keysort([b-1,a-2,b-3],[a-2,b-1,b-3]).")
    succeeds("keysort([b-1,a-2],[X|T]),X==a-2,T==[b-1].")
    error("keysort([],[a/b])", "type_error(pair,a/b)")
    error("keysort([a-b],[_,bad|_])", "type_error(pair,bad)")
    error("keysort([_],_)", "instantiation_error")
    error("f(a) =.. [1,a]", "type_error(atom,1)")
    error("a =.. [f(3)]", "type_error(atomic,f(3))")
    fails("a =.. [f(3)|_].")
    succeeds("f(a) =.. [F|T],F==f,T==[a].")
    # Decomposition shares the original variables. A second solution can
    # change a field, but never the orientation of a previous comparison.
    parts = ("inspect(T,R):-functor(T,F,A),T=..[H|Xs],compare(C,F,H),arg(A,T,X),"
             "Y=X,Z=t(Y,Xs),R=answer(C,A,Z). "
             "choose(T,R):- (atom(T)->R=atom;arg(1,T,X),R=X). "
             "field(I,T,R):-arg(I,T,X),R=X. "
             "same(T):-functor(T,V,V). paired(T):-T=..[Y|Y]. "
             "capture(R):-compare(X,f(X),a),R=X.")
    succeeds("inspect(f(A,B),answer(=,2,t(x,[p,x]))),B==x,A==p.", parts)
    succeeds("X=f(X),inspect(X,answer(=,1,t(Y,[Z]))),X==Y,Y==Z.", parts)
    succeeds("findall(R,((T=a;T=g(b);T=h(c)),choose(T,R)),[atom,b,c]).", parts)
    succeeds("findall(R,((I=0;I=2;I=3;I=1),field(I,f(a,b),R)),[b,a]).", parts)
    succeeds("catch((field(-1,f(a),_),fail),error(domain_error(not_less_than_zero,-1),_),true),"
             "catch((inspect(_,_),fail),error(instantiation_error,_),true),capture(>).", parts)
    fails("same(f(x)).", parts)
    fails("paired(f(x)).", parts)
    succeeds("(-3) is round(-3.5),4 is round(3.5),0 is round(-0.5).")
    succeeds("(-4) is round(-3.5000000000000004),0 is round(0.49999999999999994),"
             "4503599627370497 is round(4503599627370497.0).")
    succeeds("findall(1,fail,[]),findall(a,true,[a]).")
    succeeds(r"findall(pair(X,X),(true;true),[pair(A,B),pair(C,D)]),"
             r"A==B,C==D,A\==C,var(X),X\==A,X\==C.")
    succeeds("findall(V,(V=f(V);V=g(V)),[A,B]),A==f(A),B==g(B),var(V).")
    succeeds("findall(X,(true;true),[A,B]),A@<B,var(X).")
    succeeds("findall(K-X,bagof(V,q(K,V),X),[a-[2,1],b-[3]]).", "q(a,2). q(b,3). q(a,1).")
    succeeds("setof(X,Y^q(Y,X),[1,2]).", "q(a,2). q(b,1). q(b,2).")
    fails("bagof(x,fail,L).")
    succeeds("findall(K-L,bagof(V,q(K,V),L),[a-[2,1],b-[3]]),"
             "findall(Z,findall(T,q(Z,T),[2,3,1]),[_]).", "q(a,2). q(b,3). q(a,1).")
    succeeds("X=f(X,Y),term_variables(X,[V]),V==Y,var(Y).")
    goal("Y=g(X,Y),Y=g(A,A).", output="Y = g(...,...), X = g(...,...), A = g(...,...) ;\nfalse.\n")
    goal("X=f(Y),Y=g(X,U),same(Y).", "same(g(A,A)).",
         output="X = f(g(...,...)), Y = g(f(...),f(...)), U = f(g(...,...)) ;\nfalse.\n")
    goal("X=h(X,U,Z), U=h(X,X,C),term_variables(X,V).",
         output="X = h(...,h(...,...,C),Z), U = h(h(...,...,Z),h(...,...,Z),C), V = [C,Z] ;\nfalse.\n")
    fails("X=h(X,U,Z), U=h(X,X,C),term_variables(X,V),V==[Z,C].")
    succeeds("X=h(X,U,Z), U=h(X,X,C),copy_term(X,Q),term_variables(Q,[A,B]),"
             "arg(3,Q,B),arg(2,Q,R),arg(3,R,A),A\\==C,B\\==Z.")
    succeeds("check.",
             "check:-share(36,A,T),assertz(s(T)),s(B),term_variables(B,[Z]),Z=ok,var(A),ground(B). "
             "share(0,X,X):- !. share(N,X,A):-M is N-1,share(M,f(X,X),A).")
    error("G=(A^G),bagof(X,G,_)", "representation_error(cyclic_term)")
    shared = ("build(0,_,X,X):- !. build(N,F,X,A):- M is N-1,T=..[F,X,X],build(M,F,T,A). "
              "check:-build(36,;,true,G),once(call(G)),assertz((test:-G)),once(test),"
              "build(36,+,1,T),T=:=68719476736. "
              "many:-build(36,',',true,G),assertz((enormous:-G)),enormous.")
    succeeds("check.", shared)
    succeeds("build(2,;,true,G),findall(a,call(G),[a,a,a,a]).",shared)
    assert run("--query", "many.", "-e", shared, "--fuel", "1000", expected=3).stderr=="pending\n"
    error("functor(X,foo,-1)", "domain_error(not_less_than_zero,-1)")
    error("arg(1,x,A)", "type_error(compound,x)")
    error("X=..[]", "domain_error(non_empty_list,[])")
    fails("1=1.0.")
    succeeds("9007199254740993>9007199254740992.0,(-9007199254740992.0)>(-9007199254740993),"
             "9223372036854775807<9.223372036854776e18,(-9223372036854775808)=:=(-9.223372036854776e18).")
    succeeds("A is max(9007199254740993,9007199254740992.0),A==9007199254740993,"
             "B is min(-9007199254740992.0,-9007199254740993),B== -9007199254740993,"
             "C is max(1,1.0),C==1,D is min(1.0,1),D==1.0.")
    succeeds("1=:=1.0, 2^3^2 =:= 512, -7 div 3 =:= -3, -7 mod 3 =:= 2, -7 rem 3 =:= -1.")
    error("X is 3/0", "evaluation_error(zero_divisor)")
    error("X is 0^(-1)", "evaluation_error(undefined)")
    succeeds("(-1.0)^9007199254740993 =:= -1, (-1.0)^9007199254740994 =:= 1,"
             "(-1.0)^(-9223372036854775807) =:= -1, (-1.0)^(-9223372036854775808) =:= 1,"
             "(-1.0)**9007199254740993 =:= -1.")
    error("X is 0.5^9007199254740993", "evaluation_error(underflow)")
    error("X is 2.0^9007199254740993", "evaluation_error(float_overflow)")
    error("X is (-2)^(-1)", "type_error(float,-2)")
    succeeds("(-1)^(-3) =:= -1, (-1)^(-2) =:= 1, 2.0^(-1) =:= 0.5.")
    error("X is 2^(2^60)", "resource_error(integer)")
    succeeds("X is 2^100,X=:=1<<100,X//2^99=:=2,X mod 7=:=2,-(X)<0,abs(-(X))=:=X,X>1.0e30,X@>1.0,"
             "round(1.0e21)=:=10^21,Y is X-X,Y==0,integer(X),number_codes(X,L),number_codes(Z,L),X==Z.")
    succeeds("current_prolog_flag(max_arity,unbounded),abolish(p/100000),functor(T,p,100000),functor(T,_,100000).")
    succeeds("set_prolog_flag(unknown,fail),bagof(X,(Y^(X=1;Y=2);X=3),[3]).")
    succeeds("set_prolog_flag(unknown,fail),setof(X,(Y^(X=1;Y=2);X=3),[3]).")
    error("X is Y+1", "instantiation_error")
    for profile in ("iso", "iso-strict"):
        for formula, detail in ((r"'pi\x0\k'", r"type_error(evaluable,/('pi\x0\k',0))"),
                                ("bad(1/0)", "type_error(evaluable,/(bad,1))"),
                                ("(1/0)+Y", "evaluation_error(zero_divisor)"),
                                ("Y+(1/0)", "instantiation_error")):
            r = run("--profile", profile, "--query", f"X is {formula}.", expected=2, output="")
            assert r.stderr == f"ERROR: error({detail},/(is,2))\n", r.stderr
    succeeds("V=4+1,series(V,11).", "series(I,X):-I>0,A is I*2,X is A+1.")
    fails("V=4+1,series(V,11.0).", "series(I,X):-I>0,A is I*2,X is A+1.")
    succeeds("findall(X,retry(2,X),[4,9]),caught(0,ok).",
             "retry(I,X):-(A=I;A=3),B is A*A,X is B. "
             "caught(I,X):-catch(risky(I,X),error(evaluation_error(zero_divisor),_),X=ok). "
             "risky(I,X):-A is I+1,B is A//I,X is B+1.")
    arithmetic = "calc(N,R):-N>=2, R is 2*N. constant:-1+1=:=2."
    succeeds("V=4,calc(V+2,12),constant,call(is,X,3+2),X=5.", arithmetic)
    succeeds("catch((calc(_+1,_),fail),error(instantiation_error,(>=)/2),true).", arithmetic)
    fails("calc(3,5).", arithmetic)
    succeeds("X is 9223372036854775807+1,X==9223372036854775808,Y is -9223372036854775807-2,Y== -9223372036854775809.")
    succeeds("sum(10000,0,50005000).", "sum(0,A,A):-!. sum(N,A,S):-N>0,M is N-1,B is A+N,sum(M,B,S).")


def source_and_updates():
    succeeds("r(A), A == relates(a,b).", ":- op(600,xfx,relates). r(a relates b).")
    succeeds("p(b(0,2),xor(0,2),e(1.0,2)).",
             ":- op(9,yfx,[b,xor,e]). p(0b 2,0xor 2,1.0e 2).")
    succeeds("r(0x10,0b10,0o10,1.0e-323).", "r(16,2,8,1.0e-323).")
    succeeds("f(+,-,:-), X=(+),X==(+).", "f(+,-,:-).")
    for invalid in ["* = * .", "X= + .", "X = - - .", "integer(0'').", "integer(0'\t)."]:
        assert "syntax_error" in run("--profile","iso-strict","--query",invalid,expected=2).stderr
    goal("writeq(-(1^2)),halt.", output="- (1^2)")
    for profile in ("iso", "iso-strict", "swi"):
        run("--profile", profile, "--query",
            "op(9,fy,f),op(9,yf,f),writeq(f(f(0))),nl,op(0,fy,f),writeq(f(f(0))),halt.",
            output="f f 0\n0 f f")
        run("--profile", profile, "--query",
            "op(9,yf,f),op(9,fy,f),writeq(f(f(0))),halt.", output="f f 0")
    # The iso profile reads 1e9 as a float unless e9 is an operator that can follow
    # an integer. The name is as long as any other, and what is left of it follows.
    for operators, text, value in [
        ("op(9,xf,e9)", "1e9", "e9(1)"), ("op(9,yfx,e9)", "1e9 2", "e9(1,2)"),
        ("op(9,xf,e)", "1e-9", "-(e(1),9)"), ("op(9,xf,e0000001)", "1e0000001", "e0000001(1)"),
        ("op(9,xf,e9β)", "1e9β", "e9β(1)"), ("op(9,xf,e9_aB)", "f(1e9_aB,2)", "f(e9_aB(1),2)"),
        ("op(9,fy,e9)", "1e9", "1.0e9"), ("op(9,xf,'E9')", "1E9", "1.0e9"), ("op(9,xf,e8)", "1e9", "1.0e9"),
        ("op(9,xf,abc)", "1e9abc", "abc(1.0e9)"), ("op(9,xf,abc)", "[1e9abc,1e9]", "[abc(1.0e9),1.0e9]"),
        ("op(9,xf,e9)", "1.0e9", "1.0e9"), ("op(9,xf,e9)", "1 e9", "e9(1)"), ("op(9,xf,e9)", "-1e9", "e9(-1)"),
    ]:
        run("--profile", "iso", "--query", f"{operators},read(T),read(end),T == {value}.", stdin=f"{text}. end.")
    # What is left of the word can be a variable, which is no operator.
    for operators, text in [("true", "1e9abc"), ("true", "1e9β"), ("true", "1e9 e9"), ("true", "1e9(2)"),
                            ("op(9,xf,'X')", "1e9X"), ("op(9,xf,'_')", "1e9_"), ("op(9,xf,'_x')", "1e9_x"),
                            ("op(9,xf,'X')", "1E9X"), ("op(9,xf,'X')", "1.0e9X"), ("op(9,xf,'Β')", "1e9Β")]:
        run("--profile", "iso", "--query", f"{operators},catch(read(_),error(syntax_error(_),_),read(end)).",
            stdin=f"{text}. end.")
    run("--profile", "iso", "--query", "op(9,xf,e9),number_codes(X,\"1e9\"),X==1.0e9,"
        "number_chars(Y,[' ','1',e,'9']),Y==1.0e9.")
    # Its floats have one zero.
    for profile, zero in [("iso", "0.0"), ("iso-strict", "0.0"), ("swi", "-0.0")]:
        run("--profile", profile, "--query", "X is -(0.0),Y is 0.0*(-1),read(Z),"
            "writeq(X),nl,writeq(Y),nl,writeq(Z),halt.", stdin="-0.0.", output=f"{zero}\n" * 2 + zero)
    succeeds("r('|'(a,b),[a|b]).", ":- op(1105,xfy,'|'). r((a|b),[a|b]).")
    succeeds(r"catch((op(250,fx,[fresh,1]),fail),error(type_error(atom,1),_),true),"
             r"\+ current_op(_,_,fresh).")
    succeeds("atom_codes(ab,[97,98]),atom_chars(ab,[a,b]), [97,98]=\"ab\".")
    succeeds("r([a,b]).", ':- set_prolog_flag(double_quotes,chars). r("ab").')
    atom_mode = ":- set_prolog_flag(double_quotes,atom). "
    for profile in ["iso","iso-strict"]:
        run("--profile", profile, "--query", "p(f(a+b*c),op(x,y),signed(z)).", "-e",
            atom_mode + ':- op(500,yfx,"op"). :- op(200,fy,"signed"). '
            'p("f"(a "+" b "*" c),x "op" y,"signed" z).')
        run("--profile", profile, "--query",
            "set_prolog_flag(double_quotes,atom),read(a+b),"
            "set_prolog_flag(double_quotes,chars),read([+]),"
            "set_prolog_flag(double_quotes,codes),read([43]).", stdin='a "+" b. "+". "+".')
        for mode in ["chars","codes"]:
            run("--profile", profile, "--query",
                f"set_prolog_flag(double_quotes,{mode}),"
                "catch((read(_),fail),error(syntax_error(_),_),true).", stdin='a "+" b.')
    run("--profile","iso-strict","-e",atom_mode + 'p(a + "+").',expected=2)
    run("--profile","iso-strict","-e",atom_mode + 'p(a + ("+")).')
    for profile in ["iso", "iso-strict"]:
        run("--profile", profile, "--query",
            "current_prolog_flag(char_conversion,on),r(a,'b'),"
            "read(a),read('b'),set_prolog_flag(char_conversion,off),read('b').",
            "-e", ":- char_conversion(b,a). r(b,'b').", stdin="b. 'b'. b.")
        run("--profile", profile, "--query",
            "char_conversion(λ,β),read(β),read('λ'),get_char(' '),get_char(λ).",
            stdin="λ. 'λ'. λ")
        run("--profile", profile, "--query",
            r"char_conversion(b,'\x27\'),char_conversion(λ,'0'),"
            r"read(98),read(98),read(8),read(ok).", stdin=r"0'b. λ'b. 0'\b. ok.")
        run("--profile", profile, "--query",
            r"char_conversion(λ,'\x27\'),char_conversion(b,a),"
            r"read(98),read(97),read(39),read(ok).", stdin="0'b. 0λb. 0λλλ. ok.")
    run("--query", "char_conversion('7','8'),number_codes(7,[55]),"
        "current_prolog_flag(char_conversion,on),read(8).", stdin="7.")
    succeeds("r(a).", ":- char_conversion(b,a). :- set_prolog_flag(char_conversion,on). r(b).")
    run("--query", "char_conversion('A',a),char_conversion('&',','),char_conversion('^',''''),"
        "set_prolog_flag(char_conversion,on),read('A&A'),read('a,a'),get_char(' '),get_char('^').",
        stdin="'A&A'. ^A&A^. ^")
    succeeds("findall(A-B,atom_concat(A,B,'aλ'),[''-'aλ',a-'λ','aλ'-'']).")
    succeeds("findall(X,atom_concat(X,X,'λλ'),['λ']).")
    succeeds(r"atom_concat('a\x0\',B,'a\x0\b'),B==b.")
    succeeds("findall(A, (atom_concat(A,_,'😀b'),!), ['']).")
    fails("atom_concat(X,X,'ab').")
    goal("catch((write(begin),throw(done)),done,write(end)),nl,halt.", output="beginend\n")
    succeeds("atom_length('λβ',2),atom_chars('λβ',['λ','β']),char_code('λ',955).")
    for profile in ["iso", "iso-strict"]:
        term = r"f(λβ,λ_9,λ(α),名前,'λ x','λ+','λ\x0\')"
        run("--profile", profile, "--query", f"writeq({term}),halt.", output=term)
        run("--profile", profile, "--query", f"read({term}).", stdin=term + ".")
    succeeds("findall(A-B,atom_concat(A,B,ab),[''-ab,a-b,ab-'']).")
    succeeds("findall(P,sub_atom(abcabc,P,2,_,bc),[1,4]).")
    succeeds("findall(I-A,sub_atom(aaa,I,I,A,a),[1-1]),"
             "findall(I-L,sub_atom('aβaβa',I,L,I,'aβa'),[]).")
    succeeds("findall(B-A,sub_atom('λλλλ',B,2,A,'λλ'),[0-2,1-1,2-0]),"
             "findall(B,sub_atom('aλ🌿',B,0,_,''),[0,1,2,3]).")
    succeeds("atom_codes(T,[955,0,955,0,955]),atom_codes(P,[955,0,955]),"
             "findall(B-L,sub_atom(T,B,L,_,P),[0-3,2-3]).")
    succeeds("findall(S,sub_atom(ab,_,_,_,S),['',a,ab,'',b,'']),"
             "findall(S-A,sub_atom(aba,1,A,A,S),[b-1]).")
    succeeds("number_chars(3.3,['3','.','3']), number_codes(N,[52,50]), N==42.")
    for profile in ["iso", "iso-strict"]:
        run("--profile",profile,"--query",
            "number_chars(3.3,['3','.','3','E',+,'0']),number_codes(1.0e9,[49,46,48,69,57]),"
            "number_codes(42,[48,120,50,97]),number_chars(42,['0','4','2']).")
        run("--profile",profile,"--query",
            "number_chars(42,['4',N]),N=='2',number_codes(42,[52|Tail]),Tail==[50].")
    for text, power in [("9223372036854775808", "2^63"), ("184467440737095516160", "10*2^64"),
                        ("-9223372036854775809", "-(2^63)-1"), ("-0x8000000000000001", "-(2^63)-1"),
                        ("-184467440737095516160", "-10*2^64")]:
        succeeds(f'number_codes(N,"{text}"),N =:= {power}.')
        run("--query", f"read(N),N =:= {power},read(ok).", stdin=text + ". ok.")
    run("--query", "read(3-N),N=:=2^63+1,read(ok).", stdin="3 - 9223372036854775809. ok.")
    run("--query", "read(-9223372036854775808),read(9223372036854775807).",
        stdin="-0x8000000000000000. 9223372036854775807.")
    # Terms, goals and expressions can nest to any depth, on either side.
    for left, right in [("p(", ")"), ("[", "]"), ("(", ",x)"), ("(x,", ")"), ("- (", ")")]:
        run("--query", "read(T),T=..[_|_],read(ok).",
            stdin=left * 50000 + "x" + right * 50000 + ". ok.")
    succeeds("nest(50000,0,T),50000 is T.", "nest(0,T,T) :- !. nest(N,T,X) :- M is N-1,nest(M,T+1,X).")
    succeeds("nest(50000,0,T),50000 is T.", "nest(0,T,T) :- !. nest(N,T,X) :- M is N-1,nest(M,1+T,X).")
    for nested in ["(T,true)", "(true,T)", "(fail;T)", "(T;fail)"]:
        succeeds("nest(50000,true,T),call(T),assertz((deep:-T)),deep.",
                 f"nest(0,T,T) :- !. nest(N,T,X) :- M is N-1,nest(M,{nested},X).")
    fails("number_codes(42,[52,50,46,48]).")
    error("number_chars(1,[])", "syntax_error(_)")
    error("number_codes(1,[49,32])", "syntax_error(_)")
    succeeds("findall(X,(live(X),change(X)),[a,b]),findall(X,live(X),[a,c]).",
             ":- dynamic(live/1). live(a). live(b). "
             "change(a):-retract(live(b)),assertz(live(c)). change(b).")
    succeeds("findall(X,t(1,X),[a,b,c]).","t(1,a). t(_,b). t(1,c).")
    # New calls drop the retired prefix of both exact and wildcard
    # postings. Older calls and clause inspectors must finish their view.
    saved = (":- dynamic(e/2). e(k,a). e(k,b). e(_,w). e(k,b). e(other,z). "
             "shift(a):- !,abolish(e/2),assertz(e(k,new)),asserta(e(_,front)),"
             "findall(Y,e(k,Y),[front,new]). shift(_).")
    for predicate in ["e(k,X)", "clause(e(k,X),true)", "retract(e(k,X))"]:
        succeeds(f"findall(X,({predicate},shift(X)),[a,b,w,b]),"
                 "findall(X,e(k,X),[front,new]).",saved)
    succeeds("assertz((data(a):-true)),assertz(data(b)),"
             "findall(T-B,clause(data(T),B),[a-true,b-true]),"
             "retract(data(a)),retract((data(b):-true)).")
    succeeds("assertz(pair(X,X)),clause(pair(A,B),true),A==B,"
             "var(A),pair(one,one),pair(two,two),var(X).")
    succeeds("assertz(a(1)), asserta(a(2)), retract(a(2)), clause(a(1),true), "
             "retractall(a(_)), current_predicate(a/1), abolish(a/1), "
             r"\+ current_predicate(a/1).")
    succeeds("assertz((p(X):-X)),clause(p(Y),B),B==call(Y).")
    fails("assertz(p),clause(p,(a,3)).")
    error("clause(p,3)","type_error(callable,3)")
    error("assertz((p:-(a,3)))","type_error(callable,(a,3))")
    run("-e",":- initialization((write(boot),nl)).",output="boot\n")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "setup.pl").write_text(":- initialization(start).\n")
        (root / "facts.pl").write_text("seed(a).\n")
        (root / "main.pl").write_text(
            ":- include('setup.pl').\n"
            ":- ensure_loaded(facts).\n"
            ":- ensure_loaded('facts.pl').\n"
            "start :- findall(X,seed(X),[a]),write(ready),nl.\n")
        run(root / "main.pl", output="ready\n")
    assert "syntax_error" in run("-e","bad(.",expected=2).stderr
    for option, origin in [("-e", "source"), ("--query", "query")]:
        result = run(option, "p(\n   'bad\\x2').", expected=2)
        assert f"<{origin}>:2:4: " in result.stderr, result.stderr
    assert "<source>:2:" in run("-e","ok.\nbad(,\n a).",expected=2).stderr
    for invalid in [r"bad('\u0041').", r"bad('\e').", ":- write(impure).", ":- dynamic p/1."]:
        assert "syntax_error" in run("--profile","iso-strict","-e",invalid,expected=2,output="").stderr
    succeeds(r"p(λ), q('🀝'),s([27,32,127]).",
             r":- dynamic p/1. :- assertz(p('\u03bb')). q('\U0001F01D'). s(" + '"\\e\\s\\d").')
    run("--profile","iso","--query",r"char_code('\u03bb',955).")
    run("--profile","iso-strict","--query",r"catch((read(_),fail),error(syntax_error(_),_),true).",
        stdin=r"'\u03bb'.")
    succeeds("1e2==100.0,number_codes(X,[49,101,50]),X==100.0.")
    run("--profile","iso-strict","--query","1e2==100.0.",expected=2)
    for profile in ["iso","iso-strict"]:
        run("--profile",profile,"--query","p(foo(a),bar(b)),assertz(z),assertz(s(x)),z,s(x).",
            "-e",":- dynamic([z/0,s/1]). :- op(300,fx,[foo,bar]). p(foo a,bar b).")
        run("--profile",profile,"--query","ancestor(alice,X).",ROOT / "ancestor.pl",
            output="X = bob ;\nX = david ;\nX = carol ;\nfalse.\n")
    assert "iso-strict" in run("--list-profiles").stdout
    succeeds("p('A').", r"p('\x41\').")
    succeeds("p(foo(a),bar(b)).",":- op(300,fx,[foo,bar]). p(foo a,bar b).")


def source_goals():
    loop = ("down(0,X,X):-!. down(N,X,Y):-M is N-1,down(M,X,Y). ")
    run("-e", loop + "?- down(20000,hello,X). :- down(20000,a,a). "
        ":- initialization(write(after)).", output="X = hello ;\nfalse.\nafter")
    run("--profile", "iso-strict", "-e", loop +
        ":- initialization((down(20000,f(A),T),T=f(B),A==B,assertz(kept(a)))). "
        ":- initialization((catch((down(20000,b,X),throw(X)),b,var(X)),kept(a),write(ok))).",
        output="ok")
    run("--fuel","50","-e",loop + ":- initialization(down(20000,a,_)). "
        ":- initialization(write(unreached)).",expected=3,output="")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "worker.pl").write_text(loop + ":- initialization(down(20000,x,x)).")
        (root / "main.pl").write_text(
            ":- initialization(write(first)). :- ensure_loaded(worker). "
            ":- initialization((findall(X,down(20000,a,X),[a]),write(second))).")
        run("--profile", "iso-strict", root / "main.pl", output="firstsecond")


def source_units():
    strict = ("--profile", "iso-strict")
    accepts = ":- discontiguous((p/1,empty/0)). p(a). other. p(b)."
    run(*strict, "--query", "current_predicate(empty/0),findall(X,p(X),[a,b]).", "-e", accepts)
    run(*strict, "--query", "end_of_file,after,current_predicate(('?-')/1).",
        "-e", "?- write(side_effect). end_of_file. after.", output="true ;\nfalse.\n")
    run("-e", "?- write(side_effect). end_of_file. invalid(.", output="side_effecttrue ;\nfalse.\n")
    for decl in ["dynamic", "multifile", "discontiguous"]:
        late = f"p(a). :- {decl}(p/1)."
        assert "late_declaration" in run(*strict, "-e", late, expected=2).stderr
        run(*strict, "-e", f":- {decl}(p/1). " + late)
    for what, error in [
        ("dynamic(foo/a)", "type_error(integer,a)"),
        ("dynamic((ok/1,foo/(-1)))", "domain_error(not_less_than_zero,-1)"),
        ("discontiguous([ok/1,3])", "type_error(predicate_indicator,3)"),
        ("multifile([ok/1|_])", "instantiation_error"),
        ("dynamic([ok/1|b])", "type_error(list,"),
        ("dynamic(1/1)", "type_error(atom,1)"),
        ("dynamic(atom_length/2)", "permission_error(modify,static_procedure,"),
    ]:
        for options in [(), strict]:
            assert error in run(*options, "-e", f":- {what}. p(a).", expected=2).stderr
    for gap in ["other.", ":- op(700,xfx,t)."]:
        src = f"p(a). {gap} p(b)."
        assert "discontiguous" in run(*strict, "-e", src, expected=2).stderr
        succeeds("findall(X,p(X),[a,b]).", src)
    with tempfile.TemporaryDirectory() as work:
        main, part = Path(work) / "main.pl", Path(work) / "part.pl"
        main.write_text("p(a). :- include(part). p(c).")
        part.write_text("p(b).")
        run(*strict, "--query", "findall(X,p(X),[a,b,c]).", main)
        for prefix, nested, missing in [
            ("", ":- multifile(p/1).", "multifile"),
            (":- multifile(p/1).", "", "multifile"),
            (":- multifile(p/1). :- dynamic(p/1).", ":- multifile(p/1).", "dynamic"),
        ]:
            main.write_text(prefix + " p(a). :- ensure_loaded(part).")
            part.write_text(nested + " p(b).")
            assert missing in run(*strict, main, expected=2).stderr
            run("--query", "findall(X,p(X),[a,b]).", main)
        shared = ":- multifile(p/1). :- dynamic(p/1). "
        main.write_text(shared + ":- discontiguous(p/1). p(a). :- ensure_loaded(part). p(c).")
        part.write_text(shared + "p(b).")
        run(*strict, "--query", "assertz(p(d)),findall(X,p(X),[a,b,c,d]).", main)


def variable_order():
    # Aliasing the oldest slot to the newest does not make it younger.
    # A copy starts after both caller variables. Key sorting keeps ties.
    succeeds("var(A),var(B),var(C),C=A,compare(<,A,B),B@>C,"
             "copy_term(A,D),D@>B,sort([D,B,C,A],L),L==[A,B,D],"
             "keysort([D-d,A-a,B-b,C-c],K),K==[A-a,C-c,B-b,D-d].")
    succeeds("var(A),var(B),X=t(X,A),Y=t(Y,B),X@<Y,"
             "sort([Y,X,Y],L),L==[X,Y],compare(>,Y,X).")
    succeeds("var(A),var(B),var(C),(C=A,B@<A;true),A@<B,B@<C.")
    # The writer looks up which of two joined variables is older. A retry
    # takes the join back, whatever its branch built after the output.
    for built in ("true", "T=f(Z,W,g(Z))", "catch(throw(Z),_,true)", "write(W)"):
        succeeds("t.", f"t:-findall(O,((Z=W;true),write(Z),{built},compare(O,Z,W)),[=,<]).")
    succeeds("s(A),copy_term(A,_),fail;true.", "s(X):-(Z=W;true),write(Z),X=Z.")
    names = [f"V{i}" for i in range(1000)]
    source = f"v({','.join(names)},V0,V12,V999,_,_)."
    run("--query", "read_term(T,[variables(V),variable_names(N),singletons(S)]),"
        "arg(1,T,A),arg(13,T,B),arg(1000,T,C),arg(1001,T,D),arg(1002,T,E),arg(1003,T,F),"
        r"A==D,B==E,C==F,arg(1004,T,G),arg(1005,T,H),G\==H,"
        "V=[A|_],N=['V0'=A,'V1'=X|_],S=['V1'=X|_],halt.",stdin=source,output="")
    query = ",".join(f"var({name})" for name in names) + ",V999=V0,V11=V12."
    goal(query,output="V12 = V11, V999 = V0 ;\nfalse.\n")


def enumeration():
    succeeds("assertz(a0),assertz(b0),findall(N,(current_predicate(N/0),"
             "abolish(a0/0),abolish(b0/0),assertz(c0)),Ns),sort(Ns,[a0,b0]),"
             "findall(N,current_predicate(N/0),[c0]).")
    succeeds("op(310,fy,demo),op(320,yfx,demo),"
             "findall(P-F,(current_op(P,F,demo),op(0,fy,demo),op(0,yfx,demo)),Ps),"
             r"sort(Ps,[310-fy,320-yfx]),\+current_op(_,_,demo).")
    succeeds("char_conversion(a,b),char_conversion(c,d),"
             "findall(X-Y,(current_char_conversion(X,Y),char_conversion(c,c),"
             "char_conversion(a,a)),Cs),sort(Cs,[a-b,c-d]),"
             r"\+current_char_conversion(_,_).")
    succeeds("findall(N-V,(current_prolog_flag(N,V),set_prolog_flag(double_quotes,chars),"
             "set_prolog_flag(unknown,fail)),Pairs),"
             "contains(double_quotes-codes,Pairs),contains(unknown-error,Pairs),"
             "current_prolog_flag(double_quotes,chars).",
             "contains(H,[H|_]). contains(H,[_|T]):-contains(H,T).")
    succeeds("op(285,fy,fy),findall(P,current_op(P,X,X),[285]).")
    fails("char_conversion(a,b),current_char_conversion(X,X).")
    fails("current_op(0,_,_).")
    run("--profile","iso-strict","--query",
        "catch((current_op(0,_,_),fail),error(domain_error(operator_priority,0),_),true).")
    run("--profile","iso-strict","--query",
        "catch((current_op(a,_,_),fail),error(domain_error(operator_priority,a),_),true).")
    run("--profile","iso-strict","--query",
        "catch((current_op(_,0,_),fail),error(domain_error(operator_specifier,0),_),true).")


def standard_streams():
    global checks
    for profile in ["iso","iso-strict"]:
        # Another process must see the question before sending its answer.
        for close in ["close(user_output)", "close(S,[force(false)])"]:
            query = (f"current_output(S),write(first),{close},get_char(x),"
                     "current_output(S),write(second),halt.")
            with subprocess.Popen([CETTA, "--lang", "prolog", "--profile", profile,
                                   "--query", query], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, bufsize=0, env={**os.environ, "PATH": ""}) as proc:
                ready = select.select([proc.stdout], [], [], 5)[0]
                before = proc.stdout.read(5) if ready else b""
                after, err = proc.communicate(b"x", timeout=10)
                assert (proc.returncode, before, after, err) == (0, b"first", b"second", b"")
                checks += 1
    run("--profile","iso-strict","--query",
        r"current_output(S),stream_property(S,end_of_stream(not)),"
        r"\+at_end_of_stream(S),\+at_end_of_stream(user_output).")
    error("at_end_of_stream(user_output)","permission_error(input,stream,user_output)")
    succeeds("current_input(I),current_output(O),"
             "catch((get_byte(_),fail),error(permission_error(input,text_stream,I),_),true),"
             "catch((put_byte(1),fail),error(permission_error(output,text_stream,O),_),true).")
    error("get_byte(user_input,_)", "permission_error(input,text_stream,user_input)")
    with tempfile.TemporaryDirectory() as work:
        path = (Path(work) / "empty").as_posix().replace("'", "''")
        setup = f"open('{path}',write,S,[type(binary),alias(b)]),"
        run("--profile","iso-strict","--query", setup +
            r"\+at_end_of_stream(b),close(S),\+stream_property(S,_),"
            r"catch((at_end_of_stream(S),fail),error(existence_error(stream,S),_),true).")
        succeeds(setup+"close(S),catch((stream_property(S,_),fail),"
                 "error(existence_error(stream,S),_),true).")
        run("--profile","iso-strict","--query",
            f"open('{path}',read,I),set_input(I),get_code(-1),"
            "catch((read(_),fail),error(permission_error(input,past_end_of_stream,"
            "current_input_stream),_),true),close(I).")


def streams():
    with tempfile.TemporaryDirectory() as work:
        path = (Path(work) / "terms").as_posix().replace("'", "''")
        succeeds(f"open('{path}',write,S,[alias(tmp)]),"
                 "findall(P,stream_property(S,P),Original),"
                 "findall(P,(stream_property(S,P),(P=mode(_)->close(S);true)),Original),"
                 f"open('{path}',write,T,[alias(tmp)]),S\\==T,"
                 "catch((put_code(S,65),fail),error(existence_error(stream,S),_),true),close(T).")
        succeeds(f"open('{path}',write,S),stream_property(S,position(Before)),"
                 "findall(P,(stream_property(S,P),put_char(S,a)),Props),"
                 "contains(position(Before),Props),stream_property(S,position(After)),"
                 r"Before\==After,close(S).",
                 "contains(H,[H|_]). contains(H,[_|T]):-contains(H,T).")
        succeeds(f"open('{path}',write,S),writeq(S,f('a b',a)),put_char(S,'.'),nl(S),close(S),"
                 f"open('{path}',read,I),stream_property(I,position(P)),read(I,f('a b',a)),"
                 "set_stream_position(I,P),read(I,f('a b',a)),read(I,end_of_file),close(I).")
        succeeds(f"open('{path}',write,S,[type(binary)]),put_byte(S,255),close(S),"
                 f"open('{path}',read,I,[type(binary)]),peek_byte(I,255),get_byte(I,255),"
                 r"get_byte(I,-1),close(I),\+ current_input(I),\+ current_output(S).")
        error(f"open('{Path(work).as_posix()}',read,_)", "permission_error(open,source_sink,_)")
        succeeds(f"open('{path}',write,S),atom_codes(A,[97,0,98]),"
                 "writeq(S,f(A)),put_char(S,'.'),nl(S),close(S),"
                 f"open('{path}',read,I),read(I,f(A)),close(I).")
        for bad in [b"'a\xc0\x80b'.", b"a\xc0\x80b.", b"0'\xe2\x82."]:
            (Path(work) / "terms").write_bytes(bad + b" ok.")
            succeeds(f"open('{path}',read,S),catch((read(S,_),fail),error(syntax_error(_),_),true),"
                     "read(S,ok),close(S).")
        (Path(work) / "terms").write_bytes(b"abc")
        succeeds(f"open('{path}',append,S,[reposition(true)]),stream_property(S,position(P)),"
                 "write(S,def),set_stream_position(S,P),write(S,x),close(S).")
        assert (Path(work) / "terms").read_bytes() == b"abcxef"
        (Path(work) / "terms").write_bytes(b"")
        succeeds(f"open('{path}',read,S),stream_property(S,end_of_stream(at)),"
                 "stream_property(S,position(A)),get_code(S,-1),stream_property(S,position(B)),"
                 r"A\==B,set_stream_position(S,A),peek_code(S,-1),stream_property(S,end_of_stream(at)),"
                 "set_stream_position(S,B),stream_property(S,end_of_stream(past)),"
                 "catch((get_code(S,_),fail),error(permission_error(input,past_end_of_stream,S),_),true),close(S).")
        (Path(work) / "terms").write_bytes(b"\x80Z\xe2\x82Q")
        succeeds(f"open('{path}',read,I),"
                 "catch((peek_code(I,_),fail),error(representation_error(character),_),true),"
                 "catch((get_char(I,_),fail),error(representation_error(character),_),true),get_char(I,'Z'),"
                 "catch((get_code(I,_),fail),error(representation_error(character),_),true),get_char(I,'Q'),close(I).")
    run("--query","get_char(a),at_end_of_stream,current_input(I),"
        "stream_property(I,end_of_stream(at)),get_code(-1),stream_property(I,end_of_stream(past)).",
        stdin="a")
    run("--query","read_term(T,[variable_names(N),singletons(S)]),T=f(X,X,Y),"
        "N=['X'=X,'Y'=Y],S=['Y'=Y].",stdin="f(X,X,Y).\n")
    succeeds("current_input(I),stream_property(I,eof_action(reset)),current_output(O),"
             "stream_property(O,mode(append)),stream_property(O,eof_action(reset)).")
    goal("writeq([a,(b,c),-(1),-(-1),+(+1),1+2]),halt.", output="[a,(b,c),- (1),- -1,+ +1,1+2]")
    goal("write_term(t(A,A,B),[variable_names(['X'=A,'Z'=A,'_'=B])]),halt.", output="t(X,X,_)")
    error("write_term(a,[variable_names([X=a])])", "instantiation_error")
    error("write_term(a,[variable_names(a)])", "domain_error(write_option,variable_names(a))")
    error("close(user_output,[force(_)])", "instantiation_error")
    run("--query", r"current_input(S),stream_property(S,reposition(false)),"
        r"stream_property(S,position(P)),peek_char(λ),stream_property(S,position(P)),"
        r"get_char(λ),stream_property(S,position(Q)),P\==Q,"
        r"catch((set_stream_position(S,P),fail),error(permission_error(reposition,stream,S),_),true).",
        stdin="λ")
    goal("current_output(S),stream_property(S,position(P)),write(f(λ)),"
         r"stream_property(S,position(Q)),P\==Q,put_code(65),nl,"
         r"stream_property(S,position(R)),Q\==R,halt.",output="f(λ)A\n")
    goal("atom_codes(A,[97,0,98]),write(A),write_term(X,[variable_names([A=X])]),halt.",
         output="a\0ba\0b")
    goal("atom_codes(A,[97,0,98]),write_canonical(A),halt.", output=r"'a\x0\b'")
    error("atom_codes(A,[97,0,98]),open(A,read,_)", "domain_error(source_sink,_)")
    assert "source_sink" in run("-e",r":- include('a\x0\b').",expected=2).stderr
    error("nl(_)","instantiation_error")
    error("put_byte(user_output,ty)","type_error(byte,ty)")
    error("put_code(no_file,-1)","existence_error(stream,no_file)")
    error("put_byte(no_file,_)","instantiation_error")
    error("peek_code(-2)", "representation_error(in_character_code)")
    error("get_code(a)", "type_error(integer,a)")
    error("read_term(_, [variables(a)])","domain_error(read_option,variables(a))")
    error("stream_property(_,invalid)","domain_error(stream_property,invalid)")
    for bad in ["foo 123.", "bad(, 'inside. atom').", "bad(, f /* comment. more */).",
                "bad(, abc % comment. abc\n).", "bad(, a ... b).", r"bad('\q. text')."]:
        run("--query","catch((read(_),fail),error(syntax_error(_),_),true),read(ok).", stdin=bad+" ok.")
    # Cross both local buffers, then reject a malformed wide application
    # and reuse the reader for a fresh query with the same variable name.
    for n in (31, 32, 33, 65):
        name = "a" * n
        clause = f"{name}(a,b,c,d,e)"
        stream = (f"X={name}.\n{clause}=X.\n{name}(a,b,c,d,e,f,g,h,i,).\n"
                  "X=ok.\n")
        expected = f"X = {name} ;\nfalse.\nX = {clause} ;\nfalse.\nX = ok ;\nfalse.\n"
        assert run("--repl", stdin=stream, output=expected).stderr.count("syntax_error") == 1
    recover = "catch((read(_),fail),error(syntax_error(_),_),true),read(ok)."
    for profile in ["iso", "iso-strict"]:
        for bad in [r"'\x2'", r"'\7'", r"'\x'", r"'\x110000\'", r"0'\x2", r"0'\7",
                    r"'\u123'", r"'\U0000abc'", r'"\x0"', "'bad\ttoken. text'",
                    "0'\\x6g\\", "0'\\89\\", r"'\xZZ\'", r"'\78\'"]:
            run("--profile", profile, "--query", recover, stdin=bad + ". ok.")
        run("--profile", profile, "--query",
            "char_conversion('^','\\x27\\'),char_conversion(g,a),set_prolog_flag(char_conversion,on),"
            "read(j),read('g').", stdin=r"^\x6g\^. '\x67\'.")
    run("--query", "char_conversion('#','.'),set_prolog_flag(char_conversion,on),"
        "catch((read(_),fail),error(syntax_error(_),_),true),read(ok).",stdin="bad(,one)# ok# ")
    run("--query","get_code(C),peek_code(D),get_code(D),C=955,D=946.",stdin="λβ")
    run("--query","peek_char(C),char_code(C,0),peek_code(0),get_char(C),get_code(0).",stdin="\0\0")


def iso_grammars():
    """The third part of the standard belongs to the iso profile alone.
    What its rules mean is in iso_grammars.pl."""
    static = "permission_error(modify,static_procedure,{})"
    refused = [
        # 7.4.4. A rule defines neither a construct of grammars nor a built-in.
        ("! --> [a].", static.format("//(!,0)")),
        ("[] --> [a].", static.format("//([],0)")),
        ("[x] --> [a].", static.format("//('.',2)")),
        ("(a;b) --> [c].", static.format("//(;,2)")),
        ("'|'(a,b) --> [c].", static.format("//('|',2)")),
        ("(a->b) --> [c].", static.format("//(->,2)")),
        ("{a} --> [b].", static.format("//({},1)")),
        (r"\+ a --> [b].", static.format(r"//(\+,1)")),
        ("call(a) --> [b].", static.format("/(call,3)")),
        ("phrase(a) --> [b].", static.format("/(phrase,3)")),
        ("atom_length --> [b].", static.format("/(atom_length,2)")),
        ("_ --> [b].", "instantiation_error"),
        ("1 --> [b].", "type_error(callable,1)"),
        # 7.13.3. A semicontext is a terminal sequence.
        ("a, b --> [c].", "type_error(list,b)"),
        ("a, _ --> [c].", "instantiation_error"),
        ("a, [x|_] --> [c].", "instantiation_error"),
        ("a, !, [x] --> [c].", "type_error(list,','(!,'.'(x,[])))"),
        ("a --> 1.", "type_error(callable,1)"),
        ("a --> [x|_].", "instantiation_error"),
        ("a --> [x|y].", "type_error(list,'.'(x,y))"),
        ("a --> {1}.", "type_error(callable,','(1,"),
        ("phrase(X,Y) :- X = Y.", static.format("/(phrase,2)")),
        # 7.13.4. Name//Arity in a directive.
        (":- dynamic(a//b).", "type_error(integer,b)"),
        (":- dynamic(a//(-1)).", "domain_error(not_less_than_zero,-1)"),
        (":- dynamic([a//1,b]).", "type_error(predicate_indicator,b)"),
        (":- dynamic(phrase//0).", static.format("//(phrase,0)")),
        # The bar has a priority above that of an argument.
        ("x(a|b).", "syntax_error("),
    ]
    for source, formal in refused:
        stderr = run("--profile", "iso", "-e", source, expected=2, output="").stderr
        assert f"error({formal}" in stderr, (source, stderr)
    # The first part of the standard has none of this.
    strict = ("--profile", "iso-strict", "--query")
    run(*strict, "phrase(a,a),\\+ phrase(a,b),clause((p --> q),true),"
        "\\+ current_op(_,_,'|'),halt.", "-e", ":- dynamic((-->)/2). phrase(X,Y) :- X = Y. p --> q.")
    for source, formal in [(":- dynamic(a//0).", "type_error(predicate_indicator,//(a,0))"),
                           ("x((a|b)).", "syntax_error(")]:
        stderr = run(*strict, "true.", "-e", source, expected=2, output="").stderr
        assert f"error({formal}" in stderr, (source, stderr)


# Proof kernels and Prolog have separate dispatch and option contracts.
for options in (("--root", "test"), ("--check-mmb", "absent.mmb"), ("--emit-mmb", "absent.mmb"),
                ("--syntax", "mmb"), ("--syntax", "mg")):
    run(*options, "--query", "true.", expected=2, output="")


def iso_alternatives():
    """Distinguish both profiles' choices independently of the Ciao harness."""
    run("--profile", "swi", "--query",
        "assertz(((:-a):-true)),call((:-a)),asserta(((a:-b):-true)),call((a:-b)),halt.",
        output="")
    for mode in ("iso", "iso-strict"):
        def verify(body, stdin="", output=""):
            result = run("--profile", mode, "--query", body + ",halt.",
                         stdin=stdin, output=output)
            if result.stderr:
                raise AssertionError((mode, body, result.stderr))

        # WG17 A1. A rule or directive cannot be a head. The syntax
        # defines no predicate, even after an unsuccessful modification.
        for arity, head in [(1, "(:-a)"), (2, "(a:-b)")]:
            pi = f"(:-)/{arity}"
            modify = f"permission_error(modify,static_procedure,{pi})"
            for attempt in [f"asserta(({head}:-true))", f"assertz(({head}:-true))",
                            f"retract(({head}:-true))", f"retractall({head})", f"abolish({pi})"]:
                verify(f"catch(({attempt},fail),error({modify},_),true),"
                       f"\\+ current_predicate({pi})")
            verify(f"catch((clause({head},_),fail),"
                   f"error(permission_error(access,private_procedure,{pi}),_),true)")
            verify(f"catch((call({head}),fail),error(existence_error(procedure,{pi}),_),true)")
            for source in [f"{head} :- true.", f":- dynamic({pi})."]:
                rejected = run("--profile", mode, "-e", source, expected=2)
                assert f"permission_error(modify,static_procedure,/(:-,{arity}))" in rejected.stderr
        verify("catch((asserta((:-a)),fail),"
               "error(permission_error(modify,static_procedure,(:-)/1),_),true)")
        verify("assertz((r:-true)),r,assertz(':-'(a,b,c)),call(':-'(a,b,c))")
        verify("N = - 42,N== -42,M= -(42),compound(M),arg(1,M,42)")
        # 8.14.4.1 keeps a current_op enumeration stable. A new
        # inspection can see the added postfix operator.
        verify("op(555,fx,o),findall(S,(current_op(_,S,o),op(555,xf,o)),[fx]),"
               "current_op(555,xf,o),current_op(555,fx,o),write(o(2)),"
               "op(0,fx,o),write(o(2)),op(555,fx,o),write(o(2))", output="o 22 oo 2")

        # 7.8.10. A test runner surrounding the whole program with a
        # handler changes the observation of a throw outside catch/3.
        unhandled = "catch(true,_C,write(demoen)),throw(bla)"
        terminal_error = run("--profile", mode, "--query", unhandled + ".",
                             expected=2, output="")
        assert terminal_error.stderr == "ERROR: error(system_error,uncaught(bla))\n"
        verify("catch((" + unhandled + "),B,true),B==bla")
        # 7.11 and 8.9.4. Integers and the arity of terms and predicates have no limit. The standard
        # lists call/2 to call/8, and iso takes a goal with any number of further arguments.
        missing = "p/100000" if mode == "iso" else "call/100001"
        verify("current_prolog_flag(bounded,false),\\+current_prolog_flag(max_integer,_),current_prolog_flag(max_arity,unbounded),"
               "abolish(p/100000),functor(T,p,100000),T=..[p|As],G=..[call,p|As],"
               f"catch(call(G),error(Z,_),true),Z==existence_error(procedure,{missing}),"
               "catch(current_prolog_flag(max_procedure_arity,_),error(E,_),true),"
               "E==domain_error(prolog_flag,max_procedure_arity)")
        # 7.1.6.3 and 8.10. Only the leading quantifiers are peeled.
        for operation in ("bagof", "setof"):
            verify(f"{operation}(X,Y^((X=1,Y=2);X=3),L),L==[1,3],"
                   f"catch({operation}(A,(B^(A=1;B=2);A=3),_),error(E,_),true),"
                   "E==existence_error(procedure,(^)/2),"
                   "set_prolog_flag(unknown,fail),"
                   f"{operation}(C,(D^(C=1;D=2);C=3),R),R==[3]")
        # Character zero is an input character. Repeated peeks leave
        # the two reads independent of both lookahead and end of file.
        verify("current_input(S),peek_char(S,A),char_code(A,0),peek_code(S,0),"
               "get_char(S,B),char_code(B,0),get_code(S,0),get_code(S,97),get_code(S,-1)",
               stdin="\x00\x00a")
        conversion = "char_conversion('^',''''),set_prolog_flag(char_conversion,on),"
        verify(conversion + "catch(read(_),error(E,_),true),nonvar(E),E=syntax_error(_)",
               stdin="^b+c^")
        verify(conversion + "read('b+c'),get_char(' '),get_char('^')", stdin="^b+c^. ^")
        verify(r"number_chars(3.3,['3','.','3','E',+,'0']),\+number_chars(3.3,['3','.','4'])")
        verify("catch(X is 0^(-1),error(A,_),true),var(X),A==evaluation_error(undefined),"
               "catch(Y is 2^(2^60),error(B,_),true),var(Y),B==resource_error(integer),"
               "(-1)^(-1)=:= -1,0^0=:=1")
        # The strict specifier domain and the implicit stream designation.
        error_term = ("domain_error(operator_specifier,0)" if mode == "iso-strict"
                      else "type_error(atom,0)")
        culprit = "current_output_stream" if mode == "iso-strict" else "S"
        verify(f"catch(current_op(_,0,_),error(E,_),true),E=={error_term},"
               "current_op(1200,xfx,':-')")
        verify("current_output(S),catch(put_byte(99),error(F,_),true),"
               f"F==permission_error(output,text_stream,{culprit}),"
               "catch(put_byte(S,99),error(G,_),true),G==permission_error(output,text_stream,S)")


def shared_spaces():
    # A true atom in a clause is data. Dialect booleans occur only at the
    # library boundary. Keep duplicates and observable output order exact.
    for language, machine in [("he", None), ("petta", "1"), ("petta", "0")]:
        env = dict(os.environ, PATH="", TERM="dumb")
        if machine is not None:
            env["CETTA_PETTA_SEARCH_MACHINE"] = machine
        yes, no = ("True", "False") if language == "he" else ("true", "false")
        raised = "(prolog:raised (error (evaluation_error zero_divisor) (/ is 2)))"
        conditional = "(prolog:conditional ok () (: system undefined))"
        var = "$_" if language == "he" else "$V0"
        other = "$_" if language == "he" else "$V1"
        expected = [
            "()" if language == "he" else yes,
            f"(observed (a b a) prolog:pending (prolog:answer a) {yes} {yes} {no} "
            f"(prolog:answer b) (prolog:answer a) prolog:done (z b a) (a b a) (z b a) {yes})",
            f"(observed ((pair a a)) {no} (3) (prolog:error busy) (prolog:error fuel) "
            f"prolog:pending {yes} prolog:done {raised} (a) (prolog:error database))",
            "((+ 1 2))", "(3)", raised, "()", "(a)", f"(observed {no} (a))",
            "(observed (integral) (real) (zero) (x x))",
            "(cycles (ok ok ok) (ok) () ())",
            "(nested (a) (a b b) prolog:pending (prolog:answer (edge a z)) "
            "(prolog:answer (edge a b)) (prolog:answer (edge a b)) "
            "(prolog:answer (edge b z)) (z))",
            "(proofs (left) ((by identity (both a b)) (by left a) (by right b)) (left right) ())",
            f"(truth (prolog:conditional-answers ({conditional})) "
            f"(prolog:conditional-answers ((prolog:answer ok) {conditional} (prolog:answer ok))) "
            f"({conditional} {conditional}) prolog:pending {conditional} prolog:done)",
            f"(constraints ((prolog:conditional (pair {var} {var}) ([|] (dif {var} ban) ([])) true)))",
            f"(hidden ((prolog:answer ok) (prolog:conditional ok ([|] (freeze {var} (: user true)) "
            f"([])) true) (prolog:answer ok)) prolog:pending "
            f"(prolog:conditional ok ([|] (freeze {other} (: user fail)) ([])) true) {yes} (ok))",
            "(ordinary ((prolog:answer (prolog:conditional ok test undecided))))",
            "(margins (on) () (on))",
            "(prolog:error profile)",
        ]
        if language == "he":
            expected = [f"[{value}]" for value in expected]
        result = subprocess.run([CETTA, "--lang", language, ROOT / "shared_space.metta"],
                                env=env, text=True, capture_output=True, timeout=20)
        if result.returncode or result.stderr or result.stdout.splitlines() != expected:
            raise AssertionError((language, machine, result.returncode, result.stdout, result.stderr))
    print("PASS: HE and both PeTTa execution paths share native Prolog clause snapshots")


shared_spaces()
iso_alternatives()
iso_grammars()
terminal()
control()
long_branches()
stored_clauses()
collections()
terms()
source_and_updates()
source_goals()
source_units()
variable_order()
enumeration()
standard_streams()
streams()
print(f"PASS: {checks} native ISO Prolog source checks")
