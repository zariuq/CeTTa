"""Native SWI profile checks. This gate has no installed Prolog dependency."""

import locale
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def period_locale():
    """An installed locale that leaves the day period empty, and its name
    for the weekday of the epoch."""
    for name in ("cs_CZ.UTF-8", "de_DE.UTF-8", "pl_PL.UTF-8", "ru_RU.UTF-8", "fi_FI.UTF-8"):
        try:
            locale.setlocale(locale.LC_TIME, name)
        except locale.Error:
            continue
        try:
            period, day = time.strftime("%p", time.gmtime(0)), time.strftime("%A", time.gmtime(0))
        finally:
            locale.setlocale(locale.LC_TIME, "C")
        if not period:
            return name, day
    return None


def main():
    binary = Path(sys.argv[1]).resolve()
    probes = 0

    def check(goal, source="", profile="swi", output="", error=None):
        nonlocal probes
        args = [binary, "--lang", "prolog", "--profile", profile, "--query", goal + ",halt."]
        if isinstance(source, Path):
            args.append(source)
        elif source:
            args.extend(["-e", source])
        r = subprocess.run(args, text=True, capture_output=True, timeout=30)
        if error:
            ok = r.returncode == 2 and error in r.stderr
        else:
            ok = r.returncode == 0 and not r.stderr
        if not ok or r.stdout != output:
            raise SystemExit(f"{profile} {goal!r} gave {r.returncode}, {r.stdout!r}, {r.stderr!r}")
        probes += 1

    check(r"[] \== '[]', [] \=@= '[]', [] @< '[]', atom('[]'), \+ atom([]), "
          r"atomic([]), \+ callable([]), is_list([]), \+ is_list('[]'),"
          r"functor([a], '[|]', 2), \+ is_list('.'(a,[])), [] =.. [[]], "
          r"atom_codes(A,[91,93]), A == '[]', term_variables([A,[]], []),"
          r"setof(X,(X=[];X=A;X=[]),[[],A]),writeq([[],A,'⟨0⟩'])",
          output="[[],'[]','⟨0⟩']")
    check(r"X=f(X,[],A), Y=f(Y,'[]',B), X\=@=Y, copy_term(X,C), C=@=X,"
          r"findall(K,tagged([],K),[nil]),findall(K,tagged('[]',K),[atom])",
          "tagged([],nil). tagged('[]',atom).")
    check(r'current_prolog_flag(double_quotes,string),string("a"),atomic("a"),'
          r'\+ atom("a"),"a" \== a,"a" \== [97],string_codes("aλ😀",[97,955,128512]),'
          r'string_codes(S,[0,955]),string_length(S,2),atom_string(A,S),atom_codes(A,[0,955])')
    check(r'atom_chars(N,[97,98]), N==ab, atom_chars(N,[a,b]),atom_string(N,"ab")')
    check(r'findall(X,word("a",X),[1,3]),findall(X,word(a,X),[2,3])',
          'word("a",1). word(a,2). word(_,3).')
    check(r'X=f(X,A),Y=f(Y,B),X =@= Y, X \=@= f(Y,Y),cyclic_term(X),'
          r'copy_term(X,Z),X =@= Z,A\==B,\+is_list(X),is_list([X])')
    check(r'a(U,U,V) =@= a(W,W,Q), a(U,U,V) \=@= a(W,Q,Q), var(U), W\==Q')
    check('current_prolog_flag(bounded,false),fib(100,0,1,N),'
          'N==354224848179261915075,N =:= 2*177112424089630957538-1,'
          'integer(N),number(N), C is -N, C< -9223372036854775808,'
          'N > 1.0e20, N < 1.0e21, N mod 100 =:= 75, -N div 100 =:= -3542248481792619151,'
          'P is 2^100, P=:=1<<100, P=:=2**100, 1 is P>>100, 3 is (P xor 3) xor P,'
          '9223372036854775808 is 9223372036854775807+1, 0 is P-P,'
          'number_codes(N,Cs),number_codes(N2,Cs),N==N2,'
          'setof(V,(V=N;V=C;V=N;V=3),[C,3,N]),write(N)',
          'fib(0,A,_,A):-!. fib(N,A,B,F):-C is A+B,M is N-1,fib(M,B,C,F).',
          output="354224848179261915075")
    check('format(atom(A),"line ~d~n~s",[3,[955,98]]),atom_codes(A,[108,105,110,101,32,51,10,955,98]),'
          'format(string(S),"~w ~q ~~",[x,"abc"]),S=="x \\"abc\\" ~",format("~w",[S])',
          output='x "abc" ~')
    check(r'phrase(start(X),[open,a,b,close,tail],Rest),X==[a,b],Rest==[tail],'
          r'\+phrase(start(_),[open,close]),phrase(([a];[b]),[b]),'
          r'phrase(("ab",\+ [3]),[97,98]),phrase(([x]->[y];[z]),[x,y]),'
          r'phrase(look(C),[a],[a]),C==a',
          'start([X|Xs]) --> [open,X],{X\\==close},rest(Xs). '
          'rest([]) --> [close],!. rest([X|Xs]) --> [X],rest(Xs). look(X),[X] --> [X].')
    check(r'phrase(number(N),[45,50,46,53,101,50,120],[120]),N=:= -250,'
          r'phrase(string_without("!",[65,66]),[65,66,33],[33]),'
          r'phrase((blanks,eos),[9,32,10])', ':- use_module(library(dcg/basics)).')
    check(r'phrase(m:message(ok),[present]),\+current_predicate(message/3),'
          r'predicate_property(m:message(_,_,_),multifile),m:local(separate),local(user)',
          ':- multifile m:message//1. m:message(ok) --> [present]. '
          'm:local(separate). local(user).')
    check('true', ':- use_module(library(missing_module)).', error="existence_error(source_sink")
    check("petta_lifetimes", Path(__file__).with_name("petta_lifetimes.pl"))
    check(r"setup_call_catcher_cleanup((A=first;A=second), B=ok, Why, (C=one;C=two)),"
          r"A==first,B==ok,Why==exit,C==one,call_cleanup(true,fail)")
    check(r"setup_call_catcher_cleanup(true, true, fail, throw(unreachable)),"
          r"setup_call_catcher_cleanup(true,true,C,(X=bound,fail)),var(X),C==exit")
    check(r"catch(catch((X=body,throw(ball)),X,fail),E,true),var(X),E==ball,"
          r"catch(catch(setup_call_cleanup(true,(Y=body,throw(ball)),true),Y,fail),Z,true),"
          r"var(Y),Z==ball")
    check(r"catch(setup_call_catcher_cleanup(true,throw(pkt(X)),exception(pkt(Y)),Y=bound),"
          r"pkt(V),true),var(V),var(X)")
    check(r"catch(setup_call_cleanup(assertz(was(set)),assertz(was(bad)),_),"
          r"error(instantiation_error,context(system:setup_call_cleanup/3,_)),true),"
          r"findall(X,was(X),[set])")
    check(r"catch(setup_call_cleanup(true,throw(body),throw(close)),B,true),B==body,"
          r"catch(setup_call_cleanup(true,throw(body),throw(error(bad,ctx))),E,true),"
          r"E==error(bad,ctx)")
    check(r"catch((setup_call_catcher_cleanup(true,(X=a;X=b),C,"
          r"(var(X),assertz(event(C)),throw(error(clean,ctx)))),throw(out)),E,true),"
          r"E==out,event(external_exception(out))")
    check(r"setup_call_catcher_cleanup(true,(A=1;A=2),Why,assertz(end(Why))),!,"
          r"A==1,Why== !,findall(K,end(K),[!])")
    check(r"nb_setval(k,f(A,A)),nb_getval(k,f(B,C)),B==C,A\==B,"
          r"nb_current(k,f(B,B)),nb_linkval(alias,box(B)),nb_getval(alias,Box),"
          r"nb_setarg(1,Box,done),nb_getval(alias,box(done)),"
          r"nb_delete(k),nb_delete(k),\+nb_current(k,_),"
          r"catch(nb_getval(k,_),error(existence_error(variable,k),_),true)")
    check(r"Box=box([]),nb_linkval(k,Box),push(k,a),push(k,b),"
          r"Box==box([b,a]), \+nb_setarg(2,Box,skip),"
          r"catch(nb_setarg(-1,Box,a),error(domain_error(not_less_than_zero,-1),_),true)",
          "push(K,V):-nb_current(K,Box),arg(1,Box,Old),nb_setarg(1,Box,[V|Old]).")
    check(r"findall(A,(X=seen(_),(nb_setarg(1,X,set),fail;arg(1,X,A))),[set]),"
          r"fresh(B),nb_setarg(1,B,b),B==box(b),fresh(C),C==box(a)", "fresh(box(a)).")
    check(r"Y=box(old),nb_linkval(k,Y),nb_linkval(h,Y),nb_setval(c,Y),"
          r"nb_getval(k,T),nb_setarg(1,T,new),nb_getval(h,box(new)),nb_getval(c,box(old)),"
          r"findall(K,nb_current(K,_),Keys),sort(Keys,[c,h,k])")
    check(r"setup_call_catcher_cleanup(true,halt,R,writeq(R))",
          output="exception(unwind(halt(0)))")
    check(r"call_cleanup(repeat,write(done)),halt", output="done")

    check(r"list_to_set([x,Y,1.0,1,x,Z,Y,Y,k(Z),k(Z)],S),"
          r"S==[x,Y,1.0,1,Z,k(Z)],var(Y),var(Z),Y\==Z,"
          r"catch(list_to_set([x|_],_),error(instantiation_error,_),true),"
          r"catch(list_to_set([x|y],_),error(type_error(list,_),_),true)")
    signs = ("z(-0.0,negative). z(0.0,positive). "
             "cz(pair(0.0),positive). cz(pair(-0.0),negative). "
             "plus_zero :- 0.0 is -0.0. "
             "same(X) :- X == -0.0. linked :- nb_linkval(key,box(test)). ")
    observe = (r"0.0 =:= -0.0,0.0 \== -0.0,0.0 \= -0.0, -0.0 @< 0.0,"
               r"\+ plus_zero,\+ same(0.0),\+ subsumes_term(k(0.0),k(-0.0)),"
               r"findall(X,z(0.0,X),[positive]),findall(Y,cz(pair(-0.0),Y),[negative]),"
               r"setof(K,V^z(K,V),[-0.0,0.0]),list_to_set([0.0,-0.0,0.0],[0.0,-0.0])")
    check(observe, signs)
    check("linked," + observe, signs)
    check(r"z(0.0,X),write(X)", signs, output="positive")
    check(r"z(-0.0,X),write(X)", signs, output="negative")
    check(r"\+ (0.0 = -0.0),\+ (0.0 == -0.0),0.0 =:= -0.0")
    for profile in ("iso", "iso-strict"):
        check("0.0 = -0.0,0.0 == -0.0,0.0 =:= -0.0", profile=profile)

    check(r"findall(X,((X=a;X=a;X=b)*->true;X=wrong),[a,a,b]),"
          r"findall(X,((X=a;X=b)*->fail;X=wrong),[]),"
          r"findall(X,(fail*->fail;X=fallback),[fallback])")
    check(r"findall(X,(member(X,[a,b])*->true),[a,b]),"
          r"findall(X,call(((X=a;X=b)*->true;X=wrong)),[a,b]),"
          r"findall(X,soft(X),[a,b,z])",
          "soft(X) :- ((X=a;X=b)*->true;X=c). soft(z).")
    check(r"findall(X,condition(X),[a,z]),findall(X,action(X),[a]),"
          r"findall(K,setup_call_catcher_cleanup(true,(true*->true;fail),K,true),[exit])",
          "condition(X) :- (((X=a;X=b),!) *-> true ; X=c). condition(z). "
          "action(X) :- ((X=a;X=b) *-> ! ; X=c). action(z).")
    check(r"variant_hash(pair(A,A),H),variant_hash(pair(B,B),H),integer(H),"
          r"variant_hash(pair(C,D),K),H\==K,var(C),var(D),C\==D,"
          r"X=[k(A)|X],Y=[k(B),k(B)|Y],X=@=Y,variant_hash(X,V),variant_hash(Y,V)")
    check(r"variant_hash(f(A,A),H),nb_setval(saved,H),"
          r"variant_hash(f(B,B),I),nb_getval(saved,I),var(A),var(B)")
    check(r"length([a|T],3),T=[X,Y],var(X),var(Y),X\==Y,"
          r"length([a|L],N),N=4,!,length(L,3),\+length(Z,Z),"
          r"\+length([a|Rest],Rest),C=k(C),length([C],1)")
    check(r"catch(length([],a),error(type_error(integer,a),_),true),"
          r"catch(length(_,-1),error(domain_error(not_less_than_zero,-1),_),true),"
          r"C=[a|C],catch(length(C,_),error(type_error(list,_),_),true)")
    check(r"findall(L,select(x,[x,y,x],L),[[y,x],[x,y]]),"
          r"flatten([[a],[[],b],C|tail],[a,b,C,tail]),var(C),last([a,b],b),"
          r"findall(X,sub_term(X,p(a,a,q(b))),[p(a,a,q(b)),a,a,q(b),b])",
          ":- use_module(library(occurs)).")
    check(r"pairs_keys_values(Ps,[A,A,B,A],[1,2,3,4]),"
          r"group_pairs_by_key(Ps,G),G==[A-[1,2],B-[3],A-[4]],"
          r"pairs_values(Ps,[1,2,3,4]),pairs_keys(Ps,Keys),Keys==[A,A,B,A],A\==B",
          ":- use_module(library(pairs)).")
    check(r"empty_nb_set(S),\+add_nb_set(a,S,false),add_nb_set(a,S,true),"
          r"\+add_nb_set(a,S,true),(add_nb_set(f(X,X),S),fail;true),X=bound,"
          r"add_nb_set(f(Y,Y),S,false),add_nb_set(f(_,_),S,true),var(Y),"
          r"L=[a|L],R=[a,a|R],add_nb_set(L,S,true),add_nb_set(R,S,false)",
          ":- use_module(library(nb_set)).")
    check(r"term_factorized(p(k(X),k(X),k(Y)),T,E),T=p(A,A,k(Y)),"
          r"var(A),E==[A=k(X)],X\==Y,U=g(U),"
          r"term_factorized(p(U,U),p(R,R),S),var(R),S==[R=g(R)],"
          r"term_factorized(g(z(h(a)),z(h(a))),g(F,F),[F=z(h(a))])",
          ":- use_module(library(terms)).")
    check(r"maplist(plus(1),[2,3],[3,4]),maplist(plus,[1,2],[3,4],[4,6]),"
          r"foldl(plus,[1,2,3],0,6),partition(atom,[1,a,b,2],[a,b],[1,2]),"
          r"include(atom,[1,a],[a]),exclude(atom,[1,a],[1])",
          ":- use_module(library(apply)). plus(X,Y,Z) :- Z is X+Y.")
    check(r"calls(X),X==1", ":- dynamic calls/1. "
          ":- setup_call_cleanup(true,(true;true),assertz(calls(1))).")
    for profile in ("iso", "iso-strict"):
        check(r"catch((X=body,throw(ball)),X,true),X==ball,"
              r"catch((setup_call_cleanup(true,true,true),fail),"
              r"error(existence_error(procedure,setup_call_cleanup/3),_),true),"
              r"catch((nb_setval(k,1),fail),error(existence_error(procedure,nb_setval/2),_),true)",
              profile=profile)
    check(r"assertz((item(X):-X=rain),R),clause(H,B,R),H=item(Y),B=(Z=rain),Y==Z,"
          r"copy_term(R,C),C==R,atomic(R),\+atom(R),assertz(tag(R)),"
          r"findall(A,tag(A),[R]),erase(C),\+clause(_,_,R),\+erase(R),"
          r"asserta(item(again),Fresh),Fresh\==R,\+erase(R),item(again)")
    check(r"catch(assertz(x,foo),error(uninstantiation_error(foo),_),true),"
          r"\+current_predicate(x/0),catch(erase(1),error(type_error(db_reference,1),_),true)")
    check(r"dynamic(t/1),assertz(t(a)),assertz(t(b)),"
          r"db_snapshot_scope(S,(retract(t(a)),asserta(t(c)),"
          r"db_snapshot_scope(T,(retract(t(b)),assertz(t(d)),"
          r"findall(X,db_snapshot_call(S,t(X)),[a,b]),findall(X,db_snapshot_clause(T,t(X),true),[c,b]))),"
          r"findall(X,t(X),[c,d]))),\+db_snapshot_scope(_,fail)")
    check(r"assertz(t(a)),findall(X,(db_snapshot_scope(S,((X=1;X=2),db_snapshot_call(S,t(a)))),"
          r"catch(db_snapshot_call(S,t(_)),error(existence_error(db_snapshot,S),_),Expired=yes),"
          r"Expired==yes),[1,2]),catch(db_snapshot_scope(J,throw(out(J))),out(Id),true),"
          r"catch(db_snapshot_call(Id,t(_)),error(existence_error(db_snapshot,Id),_),Lost=yes),Lost==yes")
    check("dynamic(t/1),assertz(t(a)),db_snapshot_scope(S,(assertz(t(b)),"
          "findall(X,db_snapshot_call(S,nested(X)),[a,b]),findall(X,db_snapshot_call(S,t(X)),[a])))",
          ":- dynamic nested/1. nested(X):-t(X).")
    check(r"assertz(r(a),A),assertz(r(a),B),db_snapshot_scope(S,(erase(A),erase(B),churn(600),"
          r"asserta(r(c)),findall(X,db_snapshot_clause(S,r(X),true),[a,a]),findall(X,r(X),[c]))),"
          r"\+erase(A),\+erase(B)", "churn(0):-!. churn(N):-assertz(aux(N),R),erase(R),M is N-1,churn(M).")
    check(r"findall(I-R,nth0(I,[a,b,a],a,R),[0-[b,a],2-[a,b]]),"
          r"nth1(2,[a,b,c],b,[a,c]),nth0(1,L,x,[a,b]),L==[a,x,b],"
          r"nth0(2,T,v),T=[_,_,v|Tail],var(Tail),\+nth0(-1,[_],_),"
          r"catch(nth1(o,[a],_),error(type_error(integer,o),_),true)")
    check(r"flag(k(one),N,N+1),N==0,flag(k(two),1,old),flag(k,0,9),flag(k(_),old,2.5),"
          r"\+flag(k(_),wrong,7),flag(k(_),2.5,2),flag(7,0,word),flag(7,word,1),"
          r"flag(inc,0,2^12),flag(inc,4096,4096),"
          r"catch(flag(inc,_,1<<90),error(representation_error(int64_t(_)),_),true),"
          r"flag(inc,4096,100)")
    check(r"forall(fail,fail),forall(member(X,[a,b]),assertz(item(X))),var(X),"
          r"\+forall(member(N,[1,2]),N<2),findall(K,item(K),[a,b])")
    check(r"findall(X,with_mutex(file,with_mutex(file,(X=a;X=b))),[a]),"
          r"catch(with_mutex(file,throw(boom)),boom,true),\+with_mutex(file,fail),"
          r"with_mutex(file,true),catch(with_mutex(1,true),error(type_error(mutex,1),_),true)")
    for scope in ("transaction(", "snapshot(", "with_mutex(file,"):
        protected = f"{scope}(X=a,throw(ball)))"
        check(f"catch(catch({protected},X,Inner=yes),_,Outer=yes),"
              r"X==ball,Inner==yes,var(Outer)")
    data = ":- dynamic p/1. p(a). p(b). p(a)."
    check(r"findall(X,transaction((asserta(p(z)),(X=a;X=b))),[a]),"
          r"transaction((retract(p(a)),assertz(p(e))),[]),findall(X,p(X),[z,b,a,e])", data)
    check(r"clause(p(a),true,R),(\+transaction((erase(R),assertz(p(a),T),"
          r"nb_setval(attempt,T),flag(tries,A,A+1),fail))),clause(p(a),true,R),"
          r"nb_getval(attempt,Stale),\+erase(Stale),flag(tries,1,1),"
          r"findall(X,p(X),[a,b,a])", data)
    check(r"catch(transaction((asserta(p(x)),transaction(retract(p(a))),throw(oops))),"
          r"oops,true),findall(X,p(X),[a,b,a]),"
          r"transaction((\+transaction((retract(p(b)),fail)),assertz(p(c)))),"
          r"findall(X,p(X),[a,b,a,c])", data)
    check(r"snapshot((retractall(p(a)),asserta(p(c)),transaction(assertz(p(d))),"
          r"findall(X,p(X),Inner))),Inner==[c,b,d],findall(X,p(X),[a,b,a])", data)
    check(r"db_snapshot_scope(S,(transaction((retractall(p(a)),asserta(p(x)))),"
          r"findall(X,db_snapshot_call(S,p(X)),[a,b,a]),findall(Y,p(Y),[x,b])))", data)
    check(r"findall(X,(p(X),(X==b->transaction((retractall(p(a)),assertz(p(d))));true)),"
          r"[a,b,a]),findall(X,p(X),[b,d])", data)
    check(r"catch(transaction(setup_call_cleanup(true,(asserta(p(x)),(true;fail)),"
          r"throw(closed))),closed,true),findall(X,p(X),[a,b,a])", data)
    # Neither a detached exception nor a persistent global can turn
    # a cancelled assertion into a reference to its replacement.
    check(r"catch(transaction((assertz(esc(a),R),throw(R))),E,true),"
          r"asserta(esc(a),S),E\==S,\+clause(_,_,E),\+erase(E),clause(esc(a),true,S)")
    check(r"\+transaction((transaction((asserta(esc(a),R),nb_setval(saved,R))),fail)),"
          r"nb_getval(saved,E),assertz(esc(a),S),E\==S,\+erase(E),clause(esc(a),true,S)")
    # A clause inserted by a parent and erased by a nested transaction
    # never becomes visible again when the parent rolls back.
    check(r"\+transaction((asserta(p(front)),transaction(retract(p(front))),fail)),"
          r"transaction((assertz(p(last)),findall(X,p(X),[a,b,a,last]))),"
          r"findall(X,p(X),[a,b,a,last])", data)
    check(r"transaction((assertz(t(v)),abolish(t/1),assertz(t(w)))),"
          r"findall(X,t(X),[w]),\+transaction((abolish(t/1),fail)),\+current_predicate(t/1)")
    for profile in ("iso", "iso-strict"):
        check("transaction(x),flag(a,b,c),snapshot(1),with_mutex(p,q),forall(a,b)",
              "transaction(x). flag(a,b,c). snapshot(1). with_mutex(p,q). forall(a,b).",
              profile=profile)

    with tempfile.TemporaryDirectory() as tmp:
        module = Path(tmp) / "word.pl"
        module.write_text(":- module(word,[pick/1,token//1]). pick(X):-hidden(X). hidden(red). "
                          "token(X) --> [X], {hidden(X)}.\n")
        main_file = Path(tmp) / "main.pl"
        main_file.write_text(":- use_module(word,[pick/1,token//1]).\n"
                             ":- use_module('word.pl',[pick/1]).\n"
                             "hidden(blue).\n")
        check(r"findall(X,pick(X),[red]),hidden(blue),\+hidden(red),phrase(token(red),[red]),"
              r"\+phrase(token(blue),[blue]),predicate_property(pick(_),imported_from(word))", main_file)
    # A captured output survives nested scopes. Only its first proof is
    # published, with no text leaking to the caller on other exit paths.
    check(r'findall(S,with_output_to(string(S),(write(a);write(b))),["a"]),'
          r'with_output_to(atom(X),(write(a),catch(with_output_to(string(_),'
          r'(write(b),throw(oh))),oh,write(c)))),X==ac,'
          r'\+with_output_to(atom(no),write(yes)),'
          r'\+with_output_to(string(_),(write(no),fail)),write(done)', output="done")
    check(r'with_output_to(codes(X,[3]),(put_code(0),write(λ))),X==[0,955,3],'
          r'with_output_to(chars(C,T),format("abc")),T=[d],C=[a,b,c,d],'
          r'catch(with_output_to(unknown_stream,write(no)),error(existence_error(stream,_),_),true)')
    check(r'X=f(V,V),term_to_atom(X,A),atom_to_term(A,T,_),T=@=X,term_to_atom(K,A),K=@=X,'
          r'atom_concat("a",12,a12),atomics_to_string([a,1,λ]," ","a 1 λ"),'
          r"atomic_list_concat(L,':','a::b:'),L==[a,'',b,'']")
    check(r'current_predicate(atom_concat/3),findall(N,current_predicate(msort/N),[2]),'
          r'predicate_property(atom_concat(_,_,_),foreign),\+current_predicate(absent/8),'
          r'findall(I,between(-1,2,I),[-1,0,1,2]),msort([b,b,a],[a,b,b]),'
          r'findall(T,sub_term(T,f(a,a)),[f(a,a),a,a])')
    check(r'X is 10/2,X==5,Y is 10.0/2,Y==5.0, Z is round(-1.5),Z == -2,'
          r'1.0Inf =:= inf, -1.0Inf < 0, 1.5NaN =\= 1.5NaN, ceil(3.1) =:= 4')
    check(r'X=f(A,B,A),term_hash(X,H),var(H),numbervars(X,2,4),'
          r"X==f('$VAR'(2),'$VAR'(3),'$VAR'(2)),term_hash(X,I),integer(I),"
          r'Y=g(Y),term_size(Y,2),term_size(f(Y,Y),5)')
    # Consume a large live answer list at once. After a retry, old output
    # variables and any delay on their elements must be independent.
    check(r'findall(N,(between(1,3,N),'
          r'findall(t(I,A,A),between(1,18000,I),L),length(L,18000),'
          r'L=[t(1,B,B),t(2,C,C)|_],B\==C,'
          r'freeze(B,V=N),B=left,V==N,last(L,t(18000,D,D)),var(D)),[1,2,3]),'
          r'var(A),var(B),var(V),var(L)')
    hook = "watch:attr_unify_hook(V,W) :- write(V-W),V \\= bad."
    check(r'put_attr(X,watch,yes),(put_attr(X,watch,bad),X=5;get_attr(X,watch,yes),X=ok)',
          hook, output="bad-5yes-ok")
    check(r'put_attr(X,watch,old),put_attr(X,watch,new),'
          r'(del_attr(X,watch),\+attvar(X),fail;attvar(X)),'
          r'Y=X,get_attr(Y,watch,new),Y=3', hook, output="new-3")
    check(r'put_attr(X,m,f(Z)),put_attr(Z,n,g(X)),term_attvars(t(X,X),[X,Z]),'
          r'del_attr(X,m),del_attr(Z,n),\+attvar(X),term_attvars(t(X,Z),[]),'
          r'catch(put_attr(2,m,1),error(uninstantiation_error(2),_),true)')
    check(r'freeze(X,(write(X),Y=4)),(X=a,fail;var(Y),X=b,Y=4),'
          r'catch((freeze(Z,throw(woke)),Z=1),woke,true),var(Z)', output="ab")
    check(r'42 #= X+35,X==7,Y #= A+B,A=2,B=3,Y==5,'
          r'findall(I,(I #< 3,member(I,[1,5,2])),[1,2]),\+ (T #= 4,T=5)',
          ":- use_module(library(clpfd)).")
    check(r'maplist([X,Y]>>(Y is X+1),[1,2],[2,3]),N=7,'
          r'maplist({N}/[X,Y]>>(Y is X+N),[1,2],[8,9]),'
          r'aggregate_all(sum(K),member(K,[1,4,5]),10),'
          r'findall(P-Q,concurrent_and(member(P,[x,y]),member(Q,[1,2])),[x-1,x-2,y-1,y-2]),'
          r'catch(concurrent_forall(true,true,[threads(2)]),error(resource_error(threads),_),true)',
          ":- use_module(library(apply)). :- use_module(library(yall)). "
          ":- use_module(library(aggregate)). :- use_module(library(thread)).")
    check(r'findall(L,findnsols(2,X,between(1,5,X),L),[[1,2],[3,4],[5]]),var(X),'
          r'findall(Y,limit(3,between(1,inf,Y)),[1,2,3]),'
          r'findall(Y,distinct(member(Y,[b,a,a,b])),[b,a]),'
          r'findall(Y,offset(1,between(1,3,Y)),[2,3]),call_nth(member(A,[a,b,c]),2),A==b',
          ":- use_module(library(solution_sequences)).")
    check(r'list_to_assoc([4-a,2-b,3-c,5-d,6-e,1-f],D),put_assoc(3,D,x,E),'
          r'get_assoc(3,D,c),get_assoc(3,E,x),\+get_assoc(0,E,_),'
          r'assoc_to_list(E,[1-f,2-b,3-x,4-a,5-d,6-e]),'
          r'sum_list([1,2,3],6),max_list([1,3,2],3),min_list([3,1,2],1)')
    check(r'random_between(7,7,7),random(R),R>=0,R<1,process_id(P),integer(P),P>0',
          ":- use_module(library(random)). :- use_module(library(process)).")
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        script = base / "start here.pl"
        script.write_text(
            ":- initialization(write(now), now).\n"
            ":- initialization(write(after), after_load).\n"
            ":- initialization(write(program), program).\n"
            ":- initialization(write(old), main).\n"
            ":- initialization(go, main).\n"
            "go :- current_prolog_flag(argv, ['α β','--silent']),write(main),halt.\n")
        for sep in ([], ["--"]):
            result = subprocess.run([binary, "--lang", "prolog", "--profile", "swi",
                                     script.name, *sep, "α β", "--silent"],
                                    cwd=base, text=True, capture_output=True, timeout=30)
            assert (result.returncode, result.stdout, result.stderr) == (0, "nowafterprogrammain", ""), result
            probes += 1
        script.write_text(":- autoload(lazy,[pick/1]).\n")
        (base / "lazy.pl").write_text(
            ":- module(lazy, [pick/1,hidden/0]).\n"
            ":- initialization(write(loaded)).\npick(a). pick(b). hidden.\n")
        check(r"current_predicate(pick/1),\+current_predicate(hidden/0),"
              r"findall(P-X,((P=one;P=two),pick(X)),[one-a,one-b,two-a,two-b]),"
              r"predicate_property(pick(_),imported_from(lazy)),\+current_predicate(hidden/0)",
              script, output="loaded")
        (base / "m λ.txt").write_bytes("aλ\r\n\nb".encode())
        script.write_text(":- use_module(library(readutil)).\n"
                          ":- prolog_load_context(directory,D),assertz(here(D)).\n")
        check(r'here(D),is_absolute_file_name(D),directory_file_path(D,"m λ.txt",Path),'
              r'absolute_file_name("m λ.txt",Path,[relative_to(D),access(read)]),'
              r'setup_call_cleanup(open(Path,read,F),'
              r'(read_line_to_string(F,"aλ"),read_line_to_string(F,""),'
              r'read_line_to_string(F,"b"),read_line_to_string(F,end_of_file)),close(F))',
              script)
    for profile in ("iso", "iso-strict"):
        check(r'current_prolog_flag(bounded,true),"a"=[97],'
              r'catch((db_snapshot_scope(_,true),fail),error(existence_error(procedure,_),_),true),'
              r'catch((X is 9223372036854775807+1,fail),error(evaluation_error(int_overflow),_),true)',
              profile=profile)
        check("a =@= a", profile=profile, error="syntax_error")
        check("true *-> true", profile=profile, error="syntax_error")
        check("'*->'(user,relation),length(ordinary,name),variant_hash(user,defined)",
              "'*->'(user,relation). length(ordinary,name). variant_hash(user,defined).",
              profile=profile)
    # Names of days and day periods follow LC_TIME, as in SWI-Prolog. A day
    # period that the locale leaves empty formats as nothing.
    query = ("stamp_date_time(0,D,'UTC'),format_time(atom(A),'%p|%P|%A',D),writeq(A),nl,halt.")
    empty = period_locale()
    for setting, expected in [("C.UTF-8", "'AM|am|Thursday'\n")] + (
            [(empty[0], f"'||{empty[1]}'\n")] if empty else []):
        env = {k: v for k, v in os.environ.items() if k != "LC_ALL"}
        env.update(LANG="C.UTF-8", LC_TIME=setting)
        result = subprocess.run([binary, "--lang", "prolog", "--profile", "swi", "--query", query],
                                text=True, capture_output=True, timeout=30, env=env)
        assert (result.returncode, result.stdout, result.stderr) == (0, expected, ""), result
        probes += 1
    if not empty:
        print("NOTE: no installed locale with an empty day period; checked C.UTF-8 only")
    print(f"PASS: {probes} native SWI profile and ISO isolation checks")


if __name__ == "__main__":
    main()
