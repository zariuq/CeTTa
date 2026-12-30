"""Native SWI profile checks. This gate has no installed Prolog dependency."""

import locale
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import threading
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

    def check(goal, source="", profile="swi", output="", error=None, reported=None, show=False):
        """The goal succeeds, or ends with ERROR. What REPORTED names, one thing
        or several in this order, is wrong in the source, which is loaded
        without it."""
        nonlocal probes
        args = [binary, "--lang", "prolog", "--profile", profile, "--query",
                goal + ("." if show else ",halt.")]
        if isinstance(source, Path):
            args.append(source)
        elif source:
            args.extend(["-e", source])
        r = subprocess.run(args, text=True, capture_output=True, timeout=30)
        # These sources are not about the variables that occur once.
        rest = re.sub(r"Warning: \S+:\d+:\n(Warning:    (Singleton|Test is always).*\n)+", "", r.stderr)
        if error:
            ok = r.returncode == 2 and error in rest
        else:
            ok = r.returncode == 0 and bool(reported) == bool(rest)
            for fault in [reported] if isinstance(reported, str) else reported or []:
                ok = ok and fault in rest
                rest = rest.partition(fault)[2]
            ok = ok and (not isinstance(reported, list) or "ERROR" not in rest)
        if not ok or r.stdout != output:
            raise SystemExit(f"{profile} {goal!r} gave {r.returncode}, {r.stdout!r}, {r.stderr!r}")
        probes += 1

    # One outer key and a wildcard admit all three rows. Structural
    # postings use more space without changing the outer estimate.
    check(r"\+predicate_property(row(_,_),indexed(_)),findall(X,row(k(1),X),[a,c]),"
          r"predicate_property(row(_,_),indexed([A])),get_dict(arguments,A,[1]),"
          r"get_dict(speedup,A,S),S=:=1,findall(Y,row(Y,b),[k(2)]),"
          r"predicate_property(row(_,_),indexed([A,B])),get_dict(arguments,B,[2])",
          "row(k(1),a). row(k(2),b). row(_,c).")

    # The first delivery has room for a consumer of the same size.
    # Repeated deliveries still collect. A request or a limit takes priority.
    texts = ('double_text(0,S,S) :- !. '
             'double_text(N,S,T) :- M is N-1,string_concat(S,S,U),double_text(M,U,T). '
             'codes(S) :- string_codes(S,L),length(L,65536),L=[955,233|_]. '
             'collections(N) :- statistics(garbage_collection,[N|_]).')
    check('double_text(15,"λé",S),garbage_collect,collections(A),'
          'codes(S),collections(A),codes(S),collections(A),codes(S),collections(B),B>A,'
          'garbage_collect,collections(C),C>B', texts)
    check('double_text(15,"λé",S),set_prolog_flag(stack_limit,2000000),'
          'catch((codes(S),fail),error(resource_error(stack),_),true)', texts)

    # A short scan can publish both results. Refusal must leave the
    # original grammar free to read, generate or wake a suspended call.
    check(r"""'$code_prefix'("β",T,[945,946,947],R),T==[945],R==[946,947]""")
    check(r"""string_codes(S,[0]),'$code_prefix'(S,T,[97,0,98],R),T==[97],R==[0,98]""")
    check(r"""'$code_prefix'("",T,[],R),T==[],R==[]""")
    check(r"""\+ '$code_prefix'("x",T,[97,120],T),var(T)""")
    check(r"""\+ '$code_prefix'("x",_,[97|_],_),\+ '$code_prefix'([120],_,[97],_)""")
    check(r"""freeze(T,fail),\+ '$code_prefix'("x",T,[97],_),attvar(T)""")
    check(r"""freeze(R,fail),\+ '$code_prefix'("x",_,[97],R),attvar(R)""")
    check(r"""freeze(Other,fail),'$code_prefix'("x",T,[97,120],R),"""
          r"""T==[97],R==[120],attvar(Other)""")
    check(r"""X=[97|X],\+ '$code_prefix'("",_,X,_)""")
    for n in (127, 128, 129):
        codes = "[" + "97," * n + "120]"
        direct = f"""'$code_prefix'("x",T,{codes},R)"""
        check((direct + f",length(T,{n}),R==[120]") if n <= 128 else r"\+ " + direct)
        check(f"""phrase(string_without("x",T),{codes},R),length(T,{n}),R==[120]""",
              ":- use_module(library(dcg/basics)).")

    quoting = (":- use_module(library(quasi_quotations)). "
               ":- quasi_quotation_syntax(first). first(_,[X],_,X).")
    check("X={|first(7)||a|},Y={|first(X)||b|}", quoting, show=True,
          output="X = 7, Y = 7 ;\nfalse.\n")
    check("writeln({|first(one)||a|})", quoting, output="one\n")
    check("undefined ; true", show=True, output="undefined ;\ntrue ;\nfalse.\n")
    check("X=f(Y,Y),dif(Y,ban),cloudy(Y),garbage_collect",
          ":- table cloudy/1. cloudy(X) :- tnot(cloudy(X)).",
          show=True, output="X = f(Y,Y), dif(Y,ban), cloudy(Y) ;\nfalse.\n")
    check("dif(X,ban),X=ok", show=True, output="X = ok ;\nfalse.\n")
    check("dif(_,ban)", show=True, output="true ;\nfalse.\n")

    check(r"[] \== '[]', [] \=@= '[]', [] @< '[]', atom('[]'), \+ atom([]), "
          r"atomic([]), \+ callable([]), is_list([]), \+ is_list('[]'),"
          r"functor([a], '[|]', 2), \+ is_list('.'(a,[])), [] =.. [[]], "
          r"atom_codes(A,[91,93]), A == '[]', term_variables([A,[]], []),"
          r"setof(X,(X=[];X=A;X=[]),[[],A]),writeq([[],A,'⟨0⟩'])",
          output="[[],'[]','⟨0⟩']")
    check(r"X=f(X,[],A), Y=f(Y,'[]',B), X\=@=Y, copy_term(X,C), C=@=X,"
          r"findall(K,tagged([],K),[nil]),findall(K,tagged('[]',K),[atom])",
          "tagged([],nil). tagged('[]',atom).")
    check(r"X=loop(X,Y),freeze(Y,integer(Y)),frozen(X,B),garbage_collect,frozen(X,A),"
          r"B=@=A,copy_term(X,M,R),M=loop(M,Z),R=[freeze(Z,user:integer(Z))],Z=word,"
          r"\+ Y=word,Y=3,frozen(X,true)")
    check(r"freeze(X,integer(X)),copy_term(X,Y),attvar(Y),copy_term_nat(X,Z),"
          r"\+attvar(Z),\+Y=word,X=4,Y=3")
    check(r"dif(X,f(Y)),copy_term(X-Y,A-B),\+ A=f(B),A=f(2),B=3,"
          r"X=f(Z),\+ Z=Y,Y=5,Z=6,dif(loop(X),loop(Y))")
    check(r"findall(X-Y,(dif(X,Y),member(X,[a,b]),member(Y,[a,b])),[a-b,b-a]),"
          r"X=cycle(X),Y=cycle(Y),\+dif(X,Y),dif(X,other(Y))")
    check(r"dif(X,1),garbage_collect,frozen(X,dif(X,1)),"
          r"(X=1;X=2),X==2,frozen(X,true)")
    check(r"empty_heap(H),add_to_heap(H,3,t(X),H1),get_from_heap(H1,K,V,R),"
          r"heap_size(R,0),K==3,X=ok,V==t(ok),ord_union([1,3],[2,3],[1,2,3])",
          ":- use_module(library(heaps)).")
    check(r"put_attr(X,test,x(X,Y)),copy_term(X,Z),get_attr(Z,test,x(Z,B)),"
          r"Y\==B,del_attr(Z,test),\+attvar(Z),attvar(X)")
    check(r"del_attrs(atom),del_attrs(_),put_attr(X,m,a),put_attr(X,n,b),"
          r"(del_attrs(X),\+attvar(X),fail;get_attr(X,m,a),get_attr(X,n,b)),"
          r"del_attrs(X),X=bound")
    check(r"freeze(X,fail),del_attrs(X),\+attvar(X),X=ok")
    check(r"dif(X,Y),del_attrs(X),\+attvar(X),attvar(Y),\+ (X=a,Y=a),X=a,Y=b")
    check(r"subtract([b,a,b,c],[a],[b,b,c]),numlist(2,5,[2,3,4,5]),\+numlist(2,1,_)",
          ":- use_module(library(lists)).")
    check(r"freeze(X,integer(X)),freeze(X,atom(X)),copy_term(X,Z,G),"
          r"G=[freeze(Z,user:integer(Z)),freeze(Z,user:atom(Z))],"
          r"frozen(X,(freeze(X,user:atom(X)),freeze(X,user:integer(X))))")
    check(r"assertz(item(a),Ref),assertz(item(b)),"
          r"findall(N,(item(N),retractall(item(_)),assertz(item(c)),garbage_collect_clauses),"
          r"[a,b]),\+erase(Ref),findall(N,item(N),[c])")
    check(r"assertz(item(a)),assertz(item(b)),db_snapshot_scope(S,"
          r"(retractall(item(_)),assertz(item(c)),garbage_collect_clauses,"
          r"findall(X,db_snapshot_call(S,item(X)),[a,b]))),findall(X,item(X),[c])")
    check(r"atom_concat(unique,atom,Y),X=f(X,Y),garbage_collect_atoms,"
          r"once((current_atom(K),K==Y)),X=f(X,Y),\+current_atom([]),\+current_atom(1)")
    check(r"gensym(base,X),gensym(base,Y),reset_gensym(base),gensym(base,A),"
          r"X==base1,Y==base2,A==X")
    tests = (":- begin_tests(group). value(7). test(good) :- assertion(value(7)). "
             "test(no,fail) :- value(4). test(exc,throws(ball)) :- throw(ball). "
             "test(bind,X==7) :- value(X). test(bad) :- fail. :- end_tests(group).")
    check("run_tests(group:[good,no,exc,bind])", tests,
          reported=[part for name in ("good", "no", "exc", "bind") for part in (f"group:{name} ", "passed")])
    check(r"\+ run_tests(group:bad)", tests, reported="test group:bad: failed")
    check("run_tests(open)", ":- begin_tests(open). test(x) :- true.", reported=["open:x ", "passed"])
    check(r"compound(f()),callable(f()),\+atom(f()),\+atomic(f()),f()\==f,"
          r"f()\=@=f,copy_term(f(),F),F==f(),\+arg(1,F,_),call(true()),"
          r"catch(functor(F,_,_),error(domain_error(compound_non_zero_arity,f()),_),true),"
          r"catch(F=.._,error(domain_error(compound_non_zero_arity,f()),_),true),"
          r"writeq([f(),f,'[]'(),[], '[]'])", output="[f(),f,'[]'(),[],'[]']")
    check(r"compare(<,f(),f(1)),compare(>,f(1),f()),a @< a(),z @< a(),"
          r"[] @< '[]','[]' @< '[]'(),f(1) \== f(),"
          r"sort([a(),[],z,'[]',a,f(1),'[]'(),a()],L),"
          r"setof(X,(X=a;X=a();X='[]'();X=[];X='[]';X=z;X=f(1)),L),writeq(L)",
          output="[[],'[]',a,z,'[]'(),a(),f(1)]")
    check(r"setof(X,(X=f();X=f;X='[]'();X=[];X='[]';X=f(0)),S),writeq(S)",
          output="[[],'[]',f,'[]'(),f(),f(0)]")
    check(r"[] \= '[]'(), '[]'() \= '[]', X=f(X,'[]'()),Y=f(Y,[]),X \= Y,"
          r"copy_term(X,Z),arg(2,Z,C),C=='[]'(),keysort(['[]'()-1,[]-2,X-3],S),"
          r"S==[[]-2,'[]'()-1,X-3],writeq(C)", output="'[]'()")
    check(r"compound_name_arguments(A,f,[]),A==f(),compound_name_arity(A,f,0),"
          r"compound_name_arguments(g(a,b),N,L),N==g,L==[a,b],"
          r"compound_name_arity(B,g,2),B=g(X,Y),X\==Y,var(X),var(Y),"
          r"catch(compound_name_arguments(a,_,_),error(type_error(compound,a),_),true),"
          r"assertz(t('[]'())),assertz(t([])),assertz(t('[]')),findall(V,t(V),['[]'(),[],'[]']),"
          r"assertz(z()),call(z()),clause(z(),true),\+retract(z()),retract(z),\+z")
    check(r"findall(X,f(X),[g(),g,[], '[]'()]),\+f('[]'),f('[]'()),"
          r"T=s(T,g()),arg(2,T,U),U==g()", "f(g()). f(g). f([]). f('[]'()).")
    check("ops(P,Q,R),P=='/'(+,2),Q=='/'(-,1),R==1+2,"
          "(a ',' b)==','(a,b),(a '|' b)=='|'(a,b)",
          "ops('+'/2,'-'/1,'+'(1,2)).")
    check("X = '-' 1", error="syntax_error")
    check("X = a '+' b", error="syntax_error")
    check("X = a 'join' b", ":- op(500,xfy,join).", error="syntax_error")
    graphs = ":- use_module(library(ugraphs)). :- use_module(library(ordsets))."
    check("vertices_edges_to_ugraph([e,c],[c-b,a-d,c-b],G),"
          "G==[a-[d],b-[],c-[b],d-[],e-[]],ugraph_layers(G,[[a,c,e],[d,b]]),"
          "top_sort(G,[a,c,e,d,b]),transpose_ugraph(G,T),edges(T,[b-c,d-a]),"
          "neighbors(c,G,[b]),neighbours(a,G,[d]),reachable(e,G,[e])", graphs)
    check(r"vertices_edges_to_ugraph([],[c-d,a-b,b-c,c-b],G),\+top_sort(G,_),"
          r"reachable(c,G,F),transpose_ugraph(G,T),reachable(c,T,B),"
          r"ord_intersection(F,B,[b,c]),ord_subtract(F,B,[d]),\+reachable(z,T,_)", graphs)
    check(r"vertices_edges_to_ugraph([X,Y],[X-Y],G),neighbors(X,G,[Z]),Z==Y,"
          r"\+ord_memberchk(Y,[X]),X\==Y,var(X),var(Y)", graphs)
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
    check(r"findall(X-Y,((X=a;X=b),phrase(select_word(Y),[x])),[a-first,b-first]),"
          r"phrase(select_word(Z),[x|Tail],Rest),Z==first,Tail==Rest,var(Rest),"
          r"catch(phrase(select_word(_),bad),error(type_error(list,bad),_),true)",
          "select_word(first) --> [x],!. select_word(second) --> [x].")
    # A grammar can change a box observed after a failed alternative.
    # The predicate of the same name with two fewer arguments is pure.
    check(r"B=box(old),(phrase(change(B),[miss]);true),B==box(changed)",
          "change(_). change(B) --> {nb_setarg(1,B,changed)},[hit].")
    check("a(1), a(2)", "a(1). :- use_module(library(missing_module)). a(2).",
          reported="source_sink `library(missing_module)' does not exist")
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
    # A handle pruned by once cannot accidentally commit a different
    # branch now occupying the same stack depth.
    check(r"once((between(1,3,_),prolog_current_choice(Old))),"
          r"findall(X,(between(1,2,X),catch(prolog_cut_to(Old),"
          r"error(existence_error(choice,Old),_),true)),[1,2])")
    check(r"prolog_current_choice(B),"
          r"call_cleanup(call_cleanup(between(1,3,I),write(inner)),write(outer)),"
          r"prolog_cut_to(B),write(I)", output="innerouter1")
    check(r"\+ (b_setval(k,box(A)),b_getval(k,box(B)),A==B,B=one,fail),"
          r"var(A),\+nb_current(k,_),catch(b_getval(k,_),error(existence_error(variable,k),_),true)")
    check(r"b_setval(k,pair(X,X)),b_getval(k,pair(A,B)),A==X,B==X,"
          r"findall(V,(member(N,[1,2]),b_setval(k,N),b_getval(k,V)),[1,2]),"
          r"catch((b_setval(k,inner),throw(ball)),ball,nb_getval(k,pair(C,C))),"
          r"X==C,once(b_setval(k,new)),b_getval(k,new)")
    check(r"nb_setval(k,old),(b_setval(k,X),nb_setval(k,last),fail;true),nb_getval(k,last),"
          r"(b_setval(k,b),nb_delete(k),b_setval(other,c),fail;true),"
          r"\+nb_current(k,_),\+nb_current(other,_)")
    check(r"nb_setval(stamp,green),nb_getval(stamp,A),(nb_setval(stamp,blue),fail;true),"
          r"b_getval(stamp,B),nb_current(stamp,B),nb_delete(stamp),A==green,B==blue,"
          r"\+nb_current(stamp,_),catch(nb_getval(stamp,_),error(existence_error(variable,stamp),_),true)")
    check(r"nb_setval(k,ready),findall(K-X,((K=one;K=two),nb_getval(k,X),nb_setval(k,later)),L),"
          r"L==[one-ready,two-later],nb_setval(k,pair(V,V)),nb_getval(k,pair(A,B)),"
          r"A==B,A\==V,A=bound,nb_getval(k,pair(bound,bound)),nb_delete(k)")
    check(r"b_setval(k,initial), (b_setval(k,changed),loop(15000),b_getval(k,changed),fail;true),"
          r"b_getval(k,initial)", "loop(0):-!. loop(N):-M is N-1,loop(M).")
    # Each retry sees the value at its own entry. A permanent write cuts
    # only the named history, even while unwinding another assignment.
    check("nb_setval(k,start),(b_setval(k,before),"
          "(walk(16000),b_getval(k,inner),fail;b_getval(k,before)),fail;b_getval(k,start)),"
          "catch((walk(16000),nb_linkval(saved,kept),throw(ball)),ball,"
          "(b_getval(k,start),b_getval(saved,kept)))",
          "walk(0):-!. walk(N):-b_setval(k,inner),M is N-1,walk(M).")
    check("b_setval(k,old),findall(P-X,((P=a;P=b),b_setval(k,first),"
          "b_setval(k,second),b_getval(k,X)),[a-second,b-second]),b_getval(k,old),"
          "catch((b_setval(k,reversible),nb_linkval(k,last),throw(stop)),stop,b_getval(k,last))")
    # A later local definition may supply several answers for a call
    # whose system meaning would be deterministic.
    check(r"findall(Y,foo(4,Y),[3,3]),\+nb_current(k,_)",
          "foo(X,Y):-b_setval(k,v),Z is X-1,Y=Z. b_setval(k,v). b_setval(k,v).")
    check("power(80,1,X), X==1208925819614629174706176",
          "power(N,I,V):-N>0,M is N-1,J is I*2,power(M,J,V). power(N,I,V):-N=<0,I=V.")
    check("findall(V,(call_cleanup(p(2,V),assertz(done)),\\+done),[2]),done",
          ":- dynamic done/0. p(X,Y):-X>0,Y=X. p(X,Y):-X=<0,Y=0.")
    # A branch keeps a shared cyclic term and a continuation above an
    # older alternative. Only its older bindings may survive retry.
    check(r'Box=box(V),b_setval(root,Box),'
          r'findall(N,(member(N,[a,b]),T=pair(W,W),R=ring(R,T,"label"),V=R,'
          r'walk(8000,R,S),b_getval(root,box(Q)),Q==S,'
          r'S=ring(S,pair(X,Y),"label"),X==Y,Y=N,W==N),[a,b]),'
          r'b_getval(root,box(Z)),var(V),V==Z,'
          r'catch((V=f(V),walk(8000,V,_),throw(stop)),stop,var(V)),var(V)',
          "walk(0,X,X):-!. walk(N,X,Y):-M is N-1,walk(M,X,Z),Y=Z.")
    # Saved solutions have separate mutable graphs even when the template
    # is ground. An older alternative retains no bindings to the answers.
    check(r"nb_setval(k,none),(findall(B,(between(1,12000,_),B=box([a])),Bs),"
          r"nth1(9000,Bs,H),nth1(9001,Bs,J),nb_setarg(1,H,changed),J==box([a]),"
          r"nb_linkval(k,H),walk(12000),fail;var(Bs),nb_getval(k,box(changed)))",
          "walk(0):-!. walk(N):-M is N-1,walk(M).")
    check(r"findall(R,(between(1,7000,N),R=ring(N,R)),Ls),"
          r"nth1(6000,Ls,Q),Q=ring(6000,T),Q==T,"
          r"findall(I-X,(between(1,4001,I),(I<4000->X=a;true)),Pairs),"
          r"nth1(4000,Pairs,4000-A),nth1(4001,Pairs,4001-B),var(A),var(B),A\==B")
    check(r"T=f(X),term_singletons(t(A,T,B,T,C,A),S),S==[B,C],"
          r"term_singletons(t(A,A),[]),term_singletons(Y,[V]),Y==V,\+term_singletons(f(_),[]),"
          r"R=s(R,Z),catch(term_singletons(R,_),error(representation_error(acyclic_term),_),true)")
    # A declaration that never ends is refused.
    check(r"D=(a/1,D),forall(member(G,[dynamic(D),table(D),meta_predicate(D)]),"
          r"catch((G,fail),error(type_error(acyclic_term,_),_),true))")
    check(r"same_length([a,b],L),L=[_,_],\+same_length([],[_]),"
          r"must_be(list_or_partial_list,[x|V]),var(V),"
          r"catch(must_be(list_or_partial_list,[x|a]),error(type_error(list,[x|a]),_),true),"
          r"plus(2,3,5),plus(X,1,6),X==5,plus(5,Y,3),Y== -2,\+plus(1,1,3),"
          r"catch(plus(_,_,1),error(instantiation_error,_),true),"
          r"catch(plus(1,2,3.0),error(type_error(integer,3.0),_),true)")
    check(r"findall(L,intersection([b,a,b,x],[a,b,c],L),[[b,a,b]]),"
          r"intersection([Y,a],[a,b],Z),Y==a,Z==[a,a],\+intersection([b],[b],[])")
    check(r"\+current_transaction(_),transaction(outer),\+current_transaction(_),"
          r"snapshot(current_transaction(_)),\+current_transaction(_),"
          r"catch(transaction(throw(x)),x,true),\+current_transaction(_)",
          "outer :- snapshot(inner). inner :- findall(G,current_transaction(G),[inner,outer]).")
    check(r"nb_setval(k,f(A,A)),nb_getval(k,f(B,C)),B==C,A\==B,"
          r"nb_current(k,f(B,B)),nb_linkval(alias,box(B)),nb_getval(alias,Box),"
          r"nb_setarg(1,Box,done),nb_getval(alias,box(done)),"
          r"nb_delete(k),nb_delete(k),\+nb_current(k,_),"
          r"catch(nb_getval(k,_),error(existence_error(variable,k),_),true)")
    # In a clause, a writable field may itself introduce the variable, or
    # refer to one already held by a caller or another compound.
    check("t", "t :- T=pair(X,X),nb_setarg(2,T,other),var(X),nb_setarg(1,T,a),"
          "nb_setarg(1,T,b),X==b,T==pair(b,other).")
    check("t", "t :- B=box(X),T=box(X),nb_setarg(1,T,b),var(X),B==box(X),"
          "U=..[box,X],nb_setarg(1,U,c),var(X),nb_setarg(1,B,a),X==a.")
    check("via_head(X,A),via_body(X,B),nb_setarg(1,A,a),nb_setarg(1,B,b),"
          "var(X),A==box(a),B==box(b)",
          "via_head(X,box(X)). via_body(X,B):-B=box(X).")
    check("observe", "observe:-fresh(B),B=box(X),nb_setarg(1,B,a),X==a,"
          "functor(T,w,17),arg(17,T,Y),nb_setarg(17,T,c),Y==c. fresh(box(_)).")
    check("T=wide(1,2,3,4,5,6,7,8,X,10,X),copy_term(T,C),nb_setarg(11,C,z),"
          "nb_setarg(9,C,y),arg(9,C,y),arg(11,C,z),var(X),"
          "nb_setarg(9,T,original),arg(11,T,original),X==original")
    check("t", "t :- T=box(X),nb_linkval(alias,T),Y=X,X=first,walk(18000),"
          "nb_getval(alias,Q),nb_setarg(1,Q,last),Y==last,X==last,T==box(last). "
          "walk(0):-!. walk(N):-M is N-1,walk(M).")
    check("t", "t :- T=box(X),(X=one,nb_setarg(1,T,V),var(V),walk(18000),"
          "nb_setarg(1,T,last),fail;T=box(Q),Q==X,var(X)). "
          "walk(0):-!. walk(N):-M is N-1,walk(M).")
    check(r"Box=box([]),nb_linkval(k,Box),push(k,a),push(k,b),"
          r"Box==box([b,a]), \+nb_setarg(2,Box,skip),"
          r"catch(nb_setarg(-1,Box,a),error(domain_error(not_less_than_zero,-1),_),true)",
          "push(K,V):-nb_current(K,Box),arg(1,Box,Old),nb_setarg(1,Box,[V|Old]).")
    check(r"findall(A,(X=seen(_),(nb_setarg(1,X,set),fail;arg(1,X,A))),[set]),"
          r"fresh(B),nb_setarg(1,B,b),B==box(b),fresh(C),C==box(a)", "fresh(box(a)).")
    # A rule introduced after the choice can still observe the identity
    # of a compound that existed before it. Undoing bindings keeps edits.
    for declaration in ("", ":- dynamic act/1. "):
        for update in ("nb_setarg(1,X,1)", "change(X)", "G=change(X),call(G)",
                       "catch(change(X),_,fail)"):
            check("run(B),B==box(1)",
                  declaration + "change(X):-nb_setarg(1,X,1). "
                  f"run(B):-B=box(0),(asserta((act(X):-{update})),act(B),fail;true).")
        check("B=box(0),Rule=(act(X):-nb_linkval(alias,X)),"
              "(assertz(Rule,Ref),act(B),erase(Ref),fail;true),"
              "nb_getval(alias,Z),nb_setarg(1,Z,v),B==box(v)", declaration)
    check("findall(X,(row(X),(X=a -> assertz(row(c)),retractall(row(b));true)),[a,b,a]),"
          "findall(X,row(X),[a,a,c,c])", ":- dynamic row/1. row(a). row(b). row(a).")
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
    check(r"map_list_to_pairs(length,[[a,b],[],[X]],L),L==[2-[a,b],0-[],1-[X]],"
          r"map_list_to_pairs(nosuch,[],[]),"
          r"findall(P,map_list_to_pairs([A,B]>>member(B,[A,0]),[1,2],P),Ps),"
          r"Ps==[[1-1,2-2],[1-1,0-2],[0-1,2-2],[0-1,0-2]],"
          r"\+map_list_to_pairs(length,a,_)",
          ":- use_module(library(pairs)).\n:- use_module(library(yall)).")
    check("map_list_to_pairs(nosuch,[a],_)", ":- use_module(library(pairs)).",
          error="existence_error(procedure,/(nosuch,2))")
    check(r"transpose_pairs([a-2,b-1,c-2,d-Z],T),T==[Z-d,1-b,2-a,2-c],"
          r"transpose_pairs([],[]),\+transpose_pairs([a],_)",
          ":- use_module(library(pairs)).")
    check(r"findall(X,clause(m:d(X),true),[1,2]),G=clause(m:s(3),true,R),G,clause(H,_,R),"
          r"H==s(3),predicate_property(m:d(_),imported_from(user)),"
          r"predicate_property(m:d(_),number_of_clauses(2)),\+retract(m:d(_)),"
          r"assertz(m:d(4)),findall(X,clause(m:d(X),true),[4]),"
          r"\+predicate_property(m:d(_),imported_from(_)),retract(m:d(4)),"
          r"findall(X,d(X),[1,2])", ":- dynamic(d/1). d(1). d(2). s(3).")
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
    check(r"assertz((item(X):-atom(X),X=rain),R),clause(H,B,R),H=item(Y),B=(atom(W),Z=rain),Y==Z,W==Z,"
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
          r"flag(inc,_,1<<90),flag(inc,X,X+1),X=:=1<<90,flag(inc,Y,100),Y=:=X+1")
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
    # A proposal records operation order even for erasures of older rows.
    check(r"clause(p(a),true,A),clause(p(b),true,B),transaction(("
          r"assertz(p(last),Z),erase(B),asserta(p(first),F),erase(A),"
          r"transaction_updates([assertz(Z),erased(B),asserta(F),erased(A)])))", data)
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
    check(r"assertz(row(a),Old),assertz(row(a),New),erase(Old),garbage_collect_clauses,"
          r"clause_property(Old,erased),clause_property(Old,predicate(user:row/1)),"
          r"\+clause_property(New,erased),\+clause_property(New,file(_)),clause_property(New,fact),"
          r"clause_property(Old,size(Bytes)),Bytes>0,clause(row(a),true,New)")
    check(r"assertz((other:rule(X):-body(X)),Ref),clause_property(Ref,module(user)),"
          r"clause_property(Ref,predicate(other:rule/1)),\+clause_property(Ref,fact)")
    for profile in ("iso", "iso-strict"):
        check("transaction(x),flag(a,b,c),snapshot(1),with_mutex(p,q),forall(a,b)",
              "transaction(x). flag(a,b,c). snapshot(1). with_mutex(p,q). forall(a,b).",
              profile=profile)

    # A directive knows the sentence that it is, also when a hook could rewrite it.
    check("findall(A-O,current_predicate_option(shown/2,A,O),[2-size(_)]),shown(a,b)",
          ":- use_module(library(predicate_options)). :- multifile user:term_expansion/2.\n"
          "user:term_expansion(other, other).\n"
          ":- predicate_options(shown/2, 2, [size(integer)]). shown(_, _).")

    with tempfile.TemporaryDirectory() as tmp:
        # A transparent call retains the caller over retries and collection.
        # An ordinary call made from its body uses the defining module.
        context = Path(tmp) / "scope_test.pl"
        context.write_text(":- module(scope_test,[through/1,seen/1,ordinary/1,lookup/3]).\n"
                           ":- module_transparent through/1,seen/1,lookup/3.\n"
                           "seen(M) :- context_module(M).\n"
                           "ordinary(M) :- context_module(M).\n"
                           "through(T) :- member(I,[a,b]),garbage_collect,seen(M),"
                           "ordinary(O),other:context_module(F),T=row(I,M,O,F).\n"
                           "lookup(X,M,P) :- strip_module(X,M,P).\n")
        check(r"findall(T,caller:through(T),Rows),"
              r"Rows==[row(a,caller,scope_test,other),row(b,caller,scope_test,other)],"
              r"seen(user),caller:seen(caller),scope_test:seen(scope_test),"
              r"caller:lookup(1:thing,caller,1:thing),caller:lookup(n:thing,n,thing)", context)
        module = Path(tmp) / "word.pl"
        # A neighbouring directory can contain the unit's own submodules.
        module.with_suffix("").mkdir()
        module.write_text(":- module(word,[pick/1,token//1]). pick(X):-hidden(X). hidden(red). "
                          "token(X) --> [X], {hidden(X)}.\n")
        main_file = Path(tmp) / "main.pl"
        main_file.write_text(":- use_module(word,[pick/1,token//1]).\n"
                             ":- use_module('word.pl',[pick/1]).\n"
                             "hidden(blue).\n")
        check(r"findall(X,pick(X),[red]),hidden(blue),\+hidden(red),phrase(token(red),[red]),"
              r"\+phrase(token(blue),[blue]),predicate_property(pick(_),imported_from(word))", main_file)
        check(r"source_file(word:pick(_),F),file_base_name(F,'word.pl'),"
              r"findall(M,source_file(M:hidden(_),F),[word]),"
              r"assertz(runtime(value)),\+source_file(runtime(_),_)", main_file)
        # Whatever is wrong in a header or a declaration is left out alone.
        unbound = "Arguments are not sufficiently instantiated"
        main_file.write_text(
            ":- module(faulty, [kept/1, 3, _, kept/(-1), kept/a, op(9999,xfx,high), kept/2,\n"
            "                   op(700,xfx,[~~>,<~~]), op(700,left,low), op(_,xfx,open)]).\n"
            ":- dynamic(4). :- dynamic((later/1, 5)). :- discontiguous(_:kept/1).\n"
            ":- meta_predicate(kept(x)). :- table(kept/b).\n"
            "kept(a ~~> b). kept(a, b <~~ c).\n")
        check("faulty:(kept(A),kept(B,C)),A=..[~~>,a,b],B==a,C=..[<~~,b,c],"
              r"\+faulty:later(_),kept(A),module_property(faulty,exported_operators(L)),"
              "L==[op(700,xfx,[~~>,<~~])]", main_file, reported=[
                  "Type error: `predicate_indicator' expected, found `3'", unbound,
                  "Domain error: `not_less_than_zero' expected, found `-1'",
                  "Type error: `integer' expected, found `a'",
                  "Domain error: `operator_priority' expected, found `9999'",
                  "Domain error: `operator_specifier' expected, found `left'", unbound,
                  "Type error: `predicate_indicator' expected, found `4'",
                  "Type error: `predicate_indicator' expected, found `5'", unbound,
                  "Domain error: `meta_argument_specifier' expected, found `x'",
                  "Type error: `integer' expected, found `b'"])
        sub = Path(tmp) / "included.pl"
        sub.write_text("\n% a comment\nincluded(X) :-\n    hidden(X).\n")
        main_file.write_text("hidden(value).\n:- include('included.pl').\n")
        check(r"clause(included(_),_,Ref),clause_property(Ref,line_count(3)),"
              r"clause_property(Ref,file(F)),file_base_name(F,'included.pl'),"
              r"clause_property(Ref,source(S)),file_base_name(S,'main.pl')", main_file)
        main_file.write_text(":- dynamic state/1. state(0). rule(X,s(X)). rule(X,t(X)). "
                             "removed(early). :- flag(loads,A,A+1).\n")
        # A reconsult keeps the identity of unchanged occurrences and runs
        # the directives again. An entered call retains the previous code.
        check("source_file(rule(_,_),File),clause(rule(_,s(_)),_,Ref),"
              "assertz(state(1)),consult(File),clause(rule(_,s(_)),_,Ref),"
              "findall(V,state(V),[0,1]),open(File,write,S),"
              "write(S,':- dynamic state/1. state(0).\nrule(T,s(T)). rule(T,u(T)).\n"
              ":- flag(loads,A,A+1).\n'),close(S),"
              "findall(Z,(rule(a,Z),consult(File)),[s(a),t(a)]),"
              "findall(Z,rule(a,Z),[s(a),u(a)]),clause(rule(_,s(_)),_,Ref),"
              "clause_property(Ref,line_count(2)),"
              r"\+current_predicate(removed/1),flag(loads,4,4)", main_file)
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
    check(r'Q=user:user:sample/N,findall(N,current_predicate(Q),Ns),msort(Ns,[1,2]),'
          r'\+current_predicate(user:sample/3)', "sample(_). sample(_,_).")
    check(r'findall(B-A,sub_string("λaλaλ",B,3,A,"λaλ"),[0-2,2-0]),'
          r'findall(S,sub_string("λa",_,1,_,S),["λ","a"]),'
          r'string_codes("λβλ",[955|Codes]),Codes==[946,955],'
          r'string_chars("xy",[X,Xs]),atom_string(X,"x"),Xs==y')
    check(r"directory_file_path(dir,'note.txt',F),directory_file_path(D,N,F),"
          r"D==dir,N=='note.txt',file_name_extension(Base,Ext,N),Base==note,Ext==txt,"
          r"\+directory_file_path(S,S,F),\+file_name_extension(T,T,N)")
    check(r'X is 10/2,X==5,Y is 10.0/2,Y==5.0, Z is round(-1.5),Z == -2,'
          r'1.0Inf =:= inf, -1.0Inf < 0, 1.5NaN =\= 1.5NaN, ceil(3.1) =:= 4')
    check(r"current_arithmetic_function(pi),current_arithmetic_function(ceil(_)),"
          r"current_arithmetic_function(1+2),\+current_arithmetic_function(a),"
          r"findall(1,(current_arithmetic_function(F),F=sin(_)),[1])")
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
    ordered = ("m:attr_unify_hook(A,V) :- write(m(A,V)). "
               "n:attr_unify_hook(A,V) :- write(n(A,V)).")
    check(r"put_attr(X,m,first),put_attr(X,n,middle),put_attr(X,m,last),"
          r"copy_term(X,A,[put_attr(A,m,last),put_attr(A,n,middle)]),"
          r"(del_attr(X,m),put_attr(X,m,again),garbage_collect,X=a,fail;X=b)",
          ordered, output="n(middle,a)m(again,a)m(last,b)n(middle,b)")
    check(r"put_attr(X,m,Y),put_attr(X,n,Z),put_attr(Y,n,X),put_attr(Z,n,t),"
          r"put_attr(U,n,u),term_attvars(X-U,V),V==[X,Y,Z,U],"
          r"copy_term(U-X,D-A,G),G=[put_attr(A,m,B),put_attr(A,n,C),"
          r"put_attr(B,n,A),put_attr(C,n,t),put_attr(D,n,u)]")
    check(r"X@<Y,(put_attr(X,m,1),X@>Y,del_attrs(X),X@>Y,fail;X@<Y),"
          r"put_attr(Y,m,2),put_attr(X,m,1),X@>Y,garbage_collect,"
          r"copy_term(X-Y,A-B,G),G==[put_attr(B,m,2),put_attr(A,m,1)]")
    check(r"freeze(X,write(one)),put_attr(X,m,two),freeze(X,write(three)),"
          r"get_attr(X,freeze,'$and'(user:write(one),user:write(three))),"
          r"(del_attr(X,freeze),X=a,fail;X=b)", ordered, output="m(two,a)onethreem(two,b)")
    check(r"freeze(X,write(z)),freeze(X,write(z)),freeze(X,write(a)),"
          r"copy_term(X,A,L),L==[freeze(A,user:write(z)),freeze(A,user:write(z)),"
          r"freeze(A,user:write(a))],frozen(X,G),"
          r"G==(freeze(X,user:write(a)),freeze(X,user:write(z))),X=ok", output="zza")
    check(r"freeze(X,write(x)),freeze(Y,write(y)),freeze(Y,write(z)),"
          r"X=Y,garbage_collect,(X=left,fail;Y=right)", output="xyzxyz")
    check(r"findall(N,(freeze(X,member(N,[1,2])),freeze(X,!),X=ok),[1,2]),"
          r"freeze(Y,write(first)),freeze(Y,throw(done)),freeze(Y,write(last)),"
          r"catch(Y=ok,done,true),var(Y)", output="first")
    # A directly installed cyclic value cannot be a finite list of calls.
    check(r"T='$and'(a,T),put_attr(X,freeze,T),copy_term(X,Y,[put_attr(Y,freeze,G)]),"
          r"cyclic_term(G),del_attrs(X)")
    check(r'put_attr(X,m,f(Z)),put_attr(Z,n,g(X)),term_attvars(t(X,X),[X,Z]),'
          r'del_attr(X,m),del_attr(Z,n),\+attvar(X),term_attvars(t(X,Z),[]),'
          r'catch(put_attr(2,m,1),error(uninstantiation_error(2),_),true)')
    check(r'freeze(X,(write(X),Y=4)),(X=a,fail;var(Y),X=b,Y=4),'
          r'catch((freeze(Z,throw(woke)),Z=1),woke,true),var(Z)', output="ab")
    check(r'42 #= X+35,X==7,Y #= A+B,A=2,B=3,Y==5,'
          r'findall(I,(I #< 3,member(I,[1,5,2])),[1,2]),\+ (T #= 4,T=5)',
          ":- use_module(library(clpfd)).")
    # A tight pair excludes two chairs even if the remaining guest has
    # more offers than could fit in an enumerated list.
    check(r'Max is 1<<80, [X,Y] ins 1..2, Z in 1..Max, all_distinct([X,Y,Z]),'
          r'fd_dom(Z,3..Max), fd_size(Z,N), N=:=Max-2',
          ":- use_module(library(clp/clpfd)).")
    check(r'maplist([X,Y]>>(Y is X+1),[1,2],[2,3]),N=7,'
          r'maplist({N}/[X,Y]>>(Y is X+N),[1,2],[8,9]),'
          r'aggregate_all(sum(K),member(K,[1,4,5]),10),'
          r'findall(P-Q,concurrent_and(member(P,[x,y]),member(Q,[1,2])),[x-1,x-2,y-1,y-2]),'
          r'concurrent_forall(true,true,[threads(2)])',
          ":- use_module(library(apply)). :- use_module(library(yall)). "
          ":- use_module(library(aggregate)). :- use_module(library(thread)).")
    check(r'findall(L,findnsols(2,X,between(1,5,X),L),[[1,2],[3,4],[5]]),var(X),'
          r'findall(Y,limit(3,between(1,inf,Y)),[1,2,3]),'
          r'findall(Y,distinct(member(Y,[b,a,a,b])),[b,a]),'
          r'findall(Y,offset(1,between(1,3,Y)),[2,3]),call_nth(member(A,[a,b,c]),2),A==b',
          ":- use_module(library(solution_sequences)).")
    check("set_prolog_flag(agc_margin,0),statistics(agc,A),"
          "forall(between(1,40,I),atom_concat(zero_margin,I,_)),statistics(agc,A),"
          "garbage_collect_atoms,statistics(agc,B),B>A,"
          "set_prolog_flag(agc_margin,10),"
          "forall(between(1,40,_),atom_concat(repeated_name,1,_)),statistics(agc,B),"
          "forall(between(1,40,K),atom_concat(fresh_name,K,_)),statistics(agc,C),C>B")
    # A collection turn borrows an executor. Stopping it leaves a later
    # request free to acquire a new one. Check the actual host workers.
    if sys.platform.startswith("linux") and Path("/proc/self/task").is_dir():
        check("workers(N),set_prolog_gc_thread(false),garbage_collect_atoms,workers(N),"
              "set_prolog_gc_thread(true),garbage_collect_atoms,workers(M),M=:=N+1,"
              "set_prolog_gc_thread(stop),returned(N),"
              "assertz(row(a)),retractall(row(_)),garbage_collect_clauses,workers(M),"
              "set_prolog_gc_thread(false),returned(N)",
              ":- dynamic row/1.\n"
              "workers(N) :- directory_files('/proc/self/task',Names),length(Names,N).\n"
              "returned(N) :- between(1,100,_),(workers(N)->!;sleep(0.001),fail).")
    # A rejected match or conversion must leave the process setting alone.
    check(r"thread_setconcurrency(Old,Old),\+thread_setconcurrency(other,3),"
          r"catch(thread_setconcurrency(_,bad),error(type_error(integer,bad),_),A=type),A==type,"
          r"catch(thread_setconcurrency(_,_),error(instantiation_error,_),B=missing),B==missing,"
          r"thread_setconcurrency(Old,Old)")
    if sys.platform.startswith("linux"):
        check("setup_call_cleanup(thread_setconcurrency(Old,3),"
              "thread_setconcurrency(3,3),thread_setconcurrency(_,Old))")
        if Path("/proc/thread-self/status").is_file() and hasattr(os, "sched_getaffinity"):
            # Read back the kernel's mask while each worker is running.
            # Two logical workers can alternate on the same host thread.
            processors = sorted(os.sched_getaffinity(0))
            check(f"launch({processors[0]},Left),launch({processors[-1]},Right),"
                  "thread_join(Left,true),thread_join(Right,true),"
                  f"thread_affinity(main,{processors},{processors})",
                  r""":- use_module(library(readutil)).
                  launch(N,T) :- thread_create((pinned(N),sleep(0.01),pinned(N)),T,[affinity([N])]).
                  pinned(N) :-
                      setup_call_cleanup(open('/proc/thread-self/status',read,S),
                                         observed(S,N),close(S)).
                  observed(S,N) :-
                      repeat,read_line_to_string(S,Line),
                      ( Line == end_of_file -> !,fail
                      ; sub_string(Line,0,_,_,"Cpus_allowed_list:"),!,
                        split_string(Line,"\t ","\t ",[_,Only]),number_string(N,Only) ).
                  """)
    # A list of debugger or reader settings has no further answers.
    # A failing test or an invalid request cannot publish a prefix.
    check(r"findall(ok,visible([+unify]),[ok]),visible(?(unify)),"
          r"\+visible([-call,?(call)]),visible(?(call)),"
          r"findall(ok,leash([-exit]),[ok]),\+leash(?(exit)),"
          r"findall(ok,style_check([+singleton]),[ok]),"
          r"catch(style_check([-singleton,invalid]),error(type_error(_,invalid),_),true),"
          r"style_check(?(singleton))")
    check("forall(between(18446744073709551613,18446744073709551615,N),"
          "(prolog_skip_level(_,N),prolog_skip_level(N,N)))")
    # The redo action names the parent. Its prefix must run again.
    check("trace,findall(X,b(X),[1,1,2]),notrace,nodebug,findall(x,entered,[x,x])",
          ":- dynamic entered/0, tried/0.\n"
          ":- multifile user:prolog_trace_interception/4.\n"
          "user:prolog_trace_interception(Port,F,_,Act) :- "
          r"(Port=redo(_),prolog_frame_attribute(F,goal,c(_)),\+tried,"
          "prolog_frame_attribute(F,parent,P),prolog_frame_attribute(P,goal,b(_)) -> "
          "assertz(tried),Act=retry(P);Act=continue).\n"
          "b(X) :- assertz(entered),c(X). c(1). c(2).")
    # Compiling a previously seen conjunction cannot bring the outer
    # collector's alternative inside that conjunction.
    check("forall(between(1,5,_),findall(D,(true,deterministic(D)),[true])),"
          "forall(between(1,5,_),findall(X-D,inside(X,D),[a-true,b-true]))",
          ":- use_module(library(lists)).\n"
          "inside(X,D) :- member(X,[a,b]),call((true,deterministic(D))).")
    # Each restraint reports its own declaration. The order of output
    # variables cannot silently turn a proof into an open answer.
    bounded = (":- use_module(library(wfs)).\n"
               ":- table a/2 as answer_abstract(1), b/2 as answer_abstract(1).\n"
               ":- table count_only/1 as max_answers(2), inp/1 as subgoal_abstract(1).\n"
               "a(f(g(x)),f(y)). b(f(y),f(g(x))). count_only(x). inp(f(g(a))).")
    check("findall(P,predicate_property(a(_,_),tabled(P)),[variant,answer_abstract(1)]),"
          "findall(P,predicate_property(count_only(_),tabled(P)),[variant,max_answers(2)]),"
          "findall(P,predicate_property(inp(_),tabled(P)),[variant,subgoal_abstract(1)])", bounded)
    check("set_prolog_flag(max_table_answer_size_action,bounded_rationality),"
          "call_delays(a(X,Y),true),X==f(g(x)),Y==f(y),"
          "call_delays(b(A,B),true),A==Y,B==X", bounded)
    check(r"set_prolog_flag(max_table_subgoal_size_action,abstract),"
          r"tnot(inp(f(g(b)))),\+tnot(inp(f(g(a))))", bounded)
    # Start both producers before releasing either of them. A reader
    # waiting for the opposite producer would complete a wait cycle.
    # A subsequent read of the completed tables does not wait.
    cycle = (":- use_module(library(tableutil)).\n"
             ":- dynamic started/1. :- table p/1 as shared. :- table q/1 as shared.\n"
             "gate(K) :- (started(K) -> true ; assertz(started(K)),"
             "thread_send_message(main,ready(K)),thread_get_message(go)).\n"
             "p(X) :- gate(p), q(Y), Y<2, X is Y+1. p(0).\n"
             "q(X) :- gate(q), p(Y), Y<2, X is Y+1. q(0).\n"
             "answers(K) :- findall(X,call(K,X),L),msort(L,[0,1,2]).\n"
             "one(K,I) :- thread_create(answers(K),I,[]),"
             "thread_get_message(main,ready(K),[timeout(4)]).")
    check("one(p,A),one(q,B),thread_send_message(A,go),thread_send_message(B,go),"
          "thread_join(A,true),thread_join(B,true),"
          "table_statistics(deadlock,D),D>0,table_statistics(wait,W),W>0,"
          "table_statistics(p(_),deadlock,P),table_statistics(q(_),deadlock,Q),D=:=P+Q,"
          "answers(p),answers(q),table_statistics(deadlock,D),table_statistics(wait,W)", cycle)
    # A reported weak import conflict cannot clear a syntax error in
    # either part of the same load. The usable exports still arrive.
    imports = (":- use_module(library(dialect/sicstus4/lists)).\n"
               ":- use_module(library(lists)).\n")
    for program in ("bad(.\n" + imports, imports + "bad(.\n"):
        check("numlist(2,3,[2,3])", program, error="Syntax error",
              output="true ;\nfalse.\n", show=True)
    # A worker has no source of its own until it starts a load. Its
    # caller is still in the same directive when the worker returns.
    loading = (":- use_module(library(thread)).\n"
               "where(X) :- (prolog_load_context(file,_) -> X=loading ; X=fresh).\n")
    check("after(yes)", loading + ":- first_solution(X,[X=ok],[]),writeln(X).\nafter(yes).",
          output="ok\n")
    check("after(yes)", loading +
          ":- where(A),first_solution(B,[where(B)],[]),where(C),writeln([A,B,C]).\n"
          ":- where(A),concurrent_and(B=row,where(C),[threads(2)]),where(D),writeln([A,B,C,D]).\n"
          ":- concurrent_forall(true,true,[threads(2)]).\nafter(yes).",
          output="[loading,fresh,loading]\n[loading,row,fresh,loading]\n")
    check("after(yes)", loading +
          ":- engine_create(B,where(B),E),engine_next(E,R),engine_destroy(E),"
          "where(S),writeln([R,S]).\nafter(yes).", output="[fresh,loading]\n")
    # Start directly at the prompt. Inside a test runner the workers
    # can reach different boundaries even for the same tagged requests.
    check("assertz((serve(N) :- engine_fetch(X),"
          "(X==read -> engine_yield(N) ; M is N+1,engine_yield(X),serve(M)))),"
          "engine_create(_,serve(0),E),"
          "findall(T,(between(1,4,I),"
          "thread_create(forall(between(1,10000,J),engine_post(E,I-J,I-J)),T,[])),Ts),"
          "findall(S,(member(T,Ts),thread_join(T,S)),Ss),"
          "engine_post(E,read,N),engine_destroy(E),writeln(Ss),writeln(N)",
          output="[true,true,true,true]\n40000\n")
    threads = (":- use_module(library(thread)). :- dynamic done/1. "
               "spin:-spin. wait(early):-setup_call_cleanup(true,spin,assertz(done(early))). "
               "wait(late). far(0):-!. far(N):- M is N-1,far(M).")
    check(r"once(concurrent_and(member(X,[early,late]),wait(X),[threads(2)])),"
          r"X==late,findall(Y,done(Y),[early])", threads)
    check(r"once(concurrent_and(member(X,[early,late]),"
          r"(X==early->with_mutex(first,spin);with_mutex(second,true)))),"
          r"X==late,with_mutex(first,true)", threads)
    check(r"catch(concurrent_and(member(X,[early,late]),"
          r"(X==early->wait(X);throw(stop))),E,true),E==stop,findall(K,done(K),[early]),"
          r"catch(concurrent_and(throw(bad),true),F,true),F==bad", threads)
    check(r"findall(X-Y,concurrent_and(member(X,[a,b,a]),"
          r"concurrent_and(member(Y,[2,1]),true)),L),msort(L,[a-1,a-1,a-2,a-2,b-1,b-2]),"
          r"findall(Z,concurrent_and(Z=f(Z),cyclic_term(Z)),[T]),T=f(T),"
          r"\+ concurrent_forall(between(1,20,N),N=\=11)", threads)
    check(r"assertz(done(0)),concurrent_forall(between(1,8,N),"
          r"with_mutex(k,(retract(done(V)),far(1800),W is V+N,assertz(done(W))))),"
          r"findall(K,done(K),[36])", threads)
    check(r"once(concurrent_and(member(X,[early,late]),"
          r"(X==early->setup_call_cleanup(true,sleep(2),assertz(done(first)));true))),"
          r"X==late,findall(K,done(K),[first]),"
          r"findall(Y,concurrent_and(member(Y,[a,b]),sleep(0.001)),L),msort(L,[a,b])", threads)
    check(r"catch(call_with_time_limit(0.02,concurrent_and(true,sleep(2))),E,true),"
          r"E==time_limit_exceeded,"
          r"concurrent_and(true,catch(call_with_time_limit(0.02,sleep(2)),F,true)),"
          r"F==time_limit_exceeded", threads + " :- use_module(library(time)).")
    check(r"call_with_inference_limit(first_solution(_,[first_solution(_,[catch(spin,_,true)],[])],[]),"
          r"1000,R),R==inference_limit_exceeded,"
          r"catch(call_with_time_limit(0.02,first_solution(_,[first_solution(_,[sleep(2)],[])],[])),E,true),"
          r"E==time_limit_exceeded", threads + " :- use_module(library(time)).")
    check(r"first_solution(X,[first_solution(_,[spin],[]),X=winner],[]),X==winner,"
          r"findall(P-Q,concurrent_and(member(P,[a,b]),first_solution(Q,[spin,Q=P],[])),Answers),"
          r"msort(Answers,[a-a,b-b])", threads)
    check(r'list_to_assoc([4-a,2-b,3-c,5-d,6-e,1-f],D),put_assoc(3,D,x,E),'
          r'get_assoc(3,D,c),get_assoc(3,E,x),\+get_assoc(0,E,_),'
          r'assoc_to_list(E,[1-f,2-b,3-x,4-a,5-d,6-e]),'
          r'sum_list([1,2,3],6),max_list([1,3,2],3),min_list([3,1,2],1)')
    check(r'random_between(7,7,7),random(R),R>=0,R<1,process_id(P),integer(P),P>0',
          ":- use_module(library(random)). :- use_module(library(process)).")
    # A recursive wait must not deadlock on the module it already
    # owns. A malformed list must raise before any trial effects.
    for outer in ("thread_wait", "thread_update"):
        check(f"catch(({outer}(thread_wait(true,[]),[]),fail),"
              "error(permission_error(thread,wait,true),_),true),thread_wait(true,[])")
    for keys, error in (("bad", "type_error(list,bad)"), ("[p/1|bad]", "type_error(list,bad)"),
                        ("[p/1|_]", "instantiation_error")):
        check(f"catch((thread_wait(assertz(started),[wait_preds({keys})]),fail),"
              f"error({error},_),true)," r"\+ started", ":- dynamic started/0.")
    # An explicit release followed by a fresh acquisition gives a new
    # obligation. A finalizer cannot release its replacement, even if
    # name, owner and depth are the same.
    check(r"with_mutex(a,(mutex_unlock(a),mutex_lock(a),garbage_collect)),"
          r"mutex_property(a,status(locked(main,1))),mutex_unlock(a),mutex_destroy(a)")
    check(r"with_mutex(a,(mutex_unlock(a),mutex_destroy(a),mutex_lock(a))),"
          r"mutex_property(a,status(locked(main,1))),mutex_unlock(a),mutex_destroy(a)")
    # Worker cancellation drains nested scopes and spends the original
    # allowance. A refused slice is delivered outside its worker.
    check(r"call_with_inference_limit(concurrent(2,[spin,true],[]),2000,R),"
          r"R==inference_limit_exceeded,\+thread_property(_,class(user))", threads)
    check(r"first_solution(X,[concurrent(2,[sleep(1),X=late],[]),X=now],[]),"
          r"X==now,\+thread_property(_,class(user))", threads)
    # A reply has one producer. Its death cannot strand a caller, even
    # if it never entered the requested goal. Timeout cleanup is scoped
    # to the individual request, never just the worker name.
    waiting = threads + " ready :- thread_send_message(main,ready),thread_get_message(done)."
    check(r"thread_create(ready,T),thread_get_message(ready),"
          r"catch(call_in_thread(T,thread_exit(early)),error(E,_),true),"
          r"E==existence_error(thread,T),thread_join(T,exited(early))", waiting)
    check(r"thread_create(ready,T),thread_get_message(ready),"
          r"call_in_thread(T,(thread_self(S),call_in_thread(main,call_in_thread(S,thread_self(A))))),"
          r"T==A,thread_send_message(T,done),thread_join(T)", waiting)
    check(r"thread_create(ready,T),thread_get_message(ready),"
          r"call_in_thread(T,(sleep(1),assertz(done(late))),[timeout(0.01),on_timeout(true)]),"
          r"call_in_thread(T,thread_self(A)),T==A,thread_send_message(T,done),"
          r"thread_join(T),\+done(late)", waiting)
    # A goal takes any number of further arguments. The strict profile has
    # call/1 to call/8 as the standard lists them.
    many = "last(_,_,_,_,_,_,_,_,_,X,X). run(X) :- call(last,1,2,3,4,5,6,7,8,9,10,X)."
    check("run(10),call(last,1,2,3,4,5,6,7,8,9,10,X),X==10", many)
    check("run(10)", many, profile="iso")
    check("run(10)", many, profile="iso-strict", error="existence_error(procedure,/(call,12))")
    # Ordinary proofs keep duplicates. Opt-in tabled calls have one
    # result per variant, including missing answers on a recursive edge.
    check(r"findall(X,edge(a,X),[b,b]),findall(Y,reach(a,Y),Xs),msort(Xs,[a,b,c]),"
          r"predicate_property(reach(_,_),tabled),findall(T,loop(T),[]),"
          r"abolish_all_tables,reach(a,c),untable(reach/2),"
          r"\+predicate_property(reach(_,_),tabled)",
          ":- table reach/2,loop/1. loop(T):-loop(T). "
          "reach(S,T):-reach(S,V),edge(V,T). reach(S,T):-edge(S,T). "
          "edge(a,b). edge(a,b). edge(b,c). edge(c,a).")
    check(r"findall(X,p(X),Xs),findall(Y,q(Y),Ys),msort(Xs,[a,b]),msort(Ys,[a,b])",
          ":- table p/1,q/1. p(X):-q(X). p(a). q(X):-p(X). q(b).")
    check(r"findall(N,t:f(N),[7]),abolish_all_tables,t:f(7)",
          ":- module(t,[f/1]). :- table f/1. f(N):-k(N). k(7). k(7).")
    check(r"findall(V,p(V),Rows),length(Rows,2),member(t(A,B),Rows),A==B,"
          r"member(t(C,D),Rows),C\==D,A\==C",
          ":- table p/1. p(t(X,X)). p(t(Y,Y)). p(t(_,_)).")
    # A conditional proof can itself carry a rational substitution.
    check(r"call_delays(late_cycle(A),D),D==user:late_cycle(A),garbage_collect,"
          r"answer_residual(late_cycle(X),open_cycle(T)),T=g(Y,B),Y==X,B==T",
          ":- use_module(library(wfs)). :- table open_cycle/1, late_cycle/1. "
          "open_cycle(X):-tnot(open_cycle(X)). late_cycle(Y):-open_cycle(X),X=g(Y,X).")
    # The caller already has a restriction. An identity relation must
    # preserve all and only the permitted bindings.
    check(r"dif(X,ban),identity(X),garbage_collect,\+ (X=ban),X=ok,"
          r"dif(Y,a),identity(Y),dif(Y,b),identity(Y),\+ (Y=a),\+ (Y=b),Y=c",
          ":- table identity/1. identity(_).")
    # Equal inputs to a user operation are still two occurrences.
    # The table publishes the result once, including on a second lookup.
    check("findall(N,n(N),[3]),findall(N,n(N),[3]),findall(X,t(X),[pair(a,a)])",
          ":- table n(lattice(plus/3)), t(lattice(join/3)). "
          "n(1). n(1). n(1). t(a). t(a). join(A,B,pair(A,B)).")
    check("findall(V,p(V),[a]),p(Y),Y==a,findall(A-B,seen(A,B),[a-a,a-c])",
          ":- dynamic seen/2. :- table p(lattice(join/3)). "
          "p(a). p(a). p(c). join(A,B,A) :- assertz(seen(A,B)).")
    check("findall(X,total(X),[2]),findall(N,part(a,N),[2]),findall(N,part(b,N),[2])",
          ":- table total(lattice(plus/3)), part(_,lattice(plus/3)). "
          "total(1):-member(K,[a,b]),part(K,_). part(_,1):-member(_,[one,two]).")
    check(r"findall(V,p(V),[2]),answer_residual(p(2),maybe),\+answer_residual(p(1),_)",
          ":- use_module(library(wfs)). :- table p(lattice(plus/3)),maybe/0. "
          "maybe:-tnot(maybe). p(1):-maybe. p(1):-maybe.")
    check(r"findall(V-D,call_delays(p(V),D),[1-true]),\+seen",
          ":- use_module(library(wfs)). :- table p(lattice(join/3)),maybe/0. "
          ":- dynamic seen/0. maybe:-tnot(maybe). p(1):-maybe. p(1):-tnot(maybe). "
          "join(A,_,A):-assertz(seen).")
    # A new producer round may revisit old proofs. A new ordered
    # combination of reads, or another occurrence in one round, counts.
    # An already supplied proof cannot run its callback a second time.
    recurrence = (
        ":- table tally(lattice(inc/3)),indirect(lattice(inc/3)),through/1,"
        "twin(lattice(inc/3)),product(lattice(inc/3)),seed/1. "
        ":- dynamic log/1. "
        "inc(A,B,C):-C is A+B,assertz(log(A-B-C)),(C>10->throw(extra);true). "
        "tally(1). tally(1):-tally(A),garbage_collect,A<4. "
        "indirect(1). indirect(1):-through(A),garbage_collect,A<2. through(A):-indirect(A). "
        "twin(1). twin(1):-twin(A),A<2,member(_,[one,two]),garbage_collect. "
        "seed(1). seed(2). seed(1):-product(_). "
        "product(1):-seed(_),garbage_collect,seed(_),garbage_collect.")
    for relation, total in [("tally", 4), ("indirect", 2), ("twin", 3), ("product", 4)]:
        transitions = ",".join(f"{n}-1-{n+1}" for n in range(1, total))
        check(f"findall(V,{relation}(V),[{total}]),"
              f"findall(P,log(P),[{transitions}])", recurrence)
    # A group can be known to exist while its minimum remains unsettled.
    # The larger value wins exactly when the smaller one is absent.
    check(r"call_residual_program(price(X),P), X==4, "
          r"P==[(price(4):-tnot(price(2))),(price(2):-maybe),(maybe:-tnot(maybe))],"
          r"\+ tnot(price(_)),abolish_table_subgoals(maybe),\+current_table(price(_),_)",
          ":- use_module(library(wfs)). :- table price(min), maybe/0. "
          "price(4). price(2):-maybe. maybe:-tnot(maybe).")
    check(r"call_residual_program(tnot(part(X)),P),var(X),"
          r"P==[(part(a):-maybe),(maybe:-tnot(maybe)),(part(b):-maybe)]",
          ":- use_module(library(wfs)). :- table part/1, maybe/0. "
          "part(a):-maybe. part(b):-maybe. maybe:-tnot(maybe).")
    check(r"catch(price(_),error(permission_error(aggregate,conditional_answers,price/1),_),"
          r"Result=blocked),Result==blocked,\+current_table(price(_),_)",
          ":- table price(lattice(join/3)), maybe/0. price(4). price(2):-maybe. "
          "maybe:-tnot(maybe). join(_,_,_) :- throw(unexpected).")
    # A user operation under an unresolved premise must be pure. Even
    # an effect following a pure first goal makes the operation unsafe.
    check(r"catch(price(_),error(permission_error(aggregate,conditional_answers,price/1),_),"
          r"Result=blocked),Result==blocked,\+seen,\+current_table(price(_),_)",
          ":- dynamic seen/0. :- table price(lattice(join/3)), maybe/0. "
          "price(4). price(2):-maybe. maybe:-tnot(maybe). "
          "join(A,B,C) :- C is min(A,B), assertz(seen).")
    # Disjoint inputs never invoke their callback, even in a hypothetical branch.
    check(r"findall(V-D,(price(V),answer_residual(price(V),D)),L),"
          r"L==[4-maybe,2-tnot(maybe)],\+tnot(price(_))",
          ":- use_module(library(wfs)). :- table price(lattice(join/3)), maybe/0. "
          "price(4):-maybe. price(2):-tnot(maybe). maybe:-tnot(maybe). "
          "join(_,_,_) :- throw(unexpected).")
    check(r"findall(V-D,(price(V),answer_residual(price(V),D)),L),"
          r"L==[4-tnot(maybe),pair(4,2)-maybe]",
          ":- use_module(library(wfs)). :- table price(lattice(join/3)), maybe/0. "
          "price(4). price(2):-maybe. maybe:-tnot(maybe). join(A,B,pair(A,B)).")
    check(r"findall(V-D,call_delays(price(V),D),[4-true])",
          ":- use_module(library(wfs)). :- table price(lattice(join/3)), maybe/0. "
          "price(4). price(2):-maybe. maybe:-tnot(maybe). join(A,B,C) :- C is max(A,B).")
    # A variable may be grounded after the table call that introduced
    # the premise. Preserve that instance through another fold and
    # compaction. Red and blue are different questions about the same row.
    closed_late = (
        ":- use_module(library(wfs)). :- table unknown/1,discard/1, "
        "price(+,lattice(least/3)), adjusted(lattice(plus/3)). "
        "unknown(X):-tnot(unknown(X)). discard(_). least(A,B,C):-C is min(A,B). "
        "price(one,4). price(one,2):-unknown(X),X=red. "
        "price(two,5):-unknown(X),X=red. price(two,7):-unknown(Y),Y=red. "
        "price(three,5):-unknown(X),X=red. price(three,7):-unknown(Y),Y=blue. "
        "price(open,4). price(open,2):-unknown(_). "
        "adjusted(N):-price(one,N). adjusted(3):-unknown(Z),Z=red.")
    check(r"discard(1),discard(2),discard(3),findall(N,adjusted(N),[4,5]),"
          r"abolish_table_subgoals(discard(_)),discard(4),garbage_collect,"
          r"answer_residual(adjusted(4),tnot(unknown(red))),"
          r"answer_residual(adjusted(5),unknown(red)),"
          r"findall(N,price(two,N),[5]),findall(N,price(three,N),[5,7]),"
          r"answer_residual(price(three,7),(unknown(blue),tnot(unknown(red)))),"
          r"abolish_table_subgoals(unknown(_)),\+current_table(adjusted(_),_)", closed_late)
    check(r"findall(N,price(open,N),[4,2]),\+tnot(price(open,_)),"
          r"answer_residual(price(open,2),unknown(X)),var(X),"
          r"answer_residual(price(open,4),tnot(unknown(Y))),var(Y)", closed_late)
    check(r"findall(N-D,call_delays(price(N),D),[4-true]),"
          r"abolish_all_tables,findall(N-D,call_delays(rev(N),D),[4-true])",
          ":- use_module(library(wfs)). :- table price(lattice(low/3)),rev(lattice(low/3)). "
          "price(4). price(2):-tnot(price(_)). rev(2):-tnot(rev(_)). rev(4). "
          "low(A,B,C):-C is min(A,B).")
    # Direct feedback of a selected minimum cannot create a new contribution.
    # A different result variable has no such guarantee.
    check(r"findall(V-D,(cost(V),answer_residual(cost(V),D)),L),"
          r"L==[4-tnot(maybe),2-maybe],\+tnot(cost(_))",
          ":- use_module(library(wfs)). :- table cost(lattice(join/3)), maybe/0. "
          "cost(4). cost(2):-maybe. "
          "cost(V):-cost(V). maybe:-tnot(maybe). join(A,B,C):-C is min(A,B).")
    check(r"catch(cost(_),error(permission_error(aggregate,conditional_answers,cost/1),_),"
          r"Result=blocked),Result==blocked,\+current_table(cost(_),_)",
          ":- table cost(lattice(join/3)), maybe/0. cost(4). cost(2):-maybe. "
          "cost(X):-cost(Y),X is Y-1. maybe:-tnot(maybe). join(A,B,C):-C is min(A,B).")
    # A fallback cannot treat an empty prefix of a recursive call as
    # evidence of failure. Try both entry orders in a single session.
    graph = ":- table win/1. move(a,b). move(b,a). move(b,d). "
    for observer, rejection in [
            ("(win(Y) *-> fail ; true)", "cut"),
            ("(win(Y) -> fail ; true)", "cut"),
            (r"\+ win(Y)", "cut"),
            (r"\+ call(win(Y))", "cut"),
            ("(once(win(Y)) -> fail ; true)", "cut"),
            ("forall(win(Y),fail)", "cut"),
            ("findall(ok,win(Y),[])", "collect"),
            ("aggregate_all(count,win(Y),0)", "collect")]:
        check("forall(member(X,[a,b,b,a]),"
              "(catch(win(X),error(permission_error(" + rejection + ",incomplete_table,win/1),_),"
              r"R=blocked), R==blocked, \+current_table(win(_),_)))",
              ":- use_module(library(aggregate)). " + graph + "win(X):-move(X,Y)," + observer + ".")
    check(r"\+win(a),win(b),abolish_all_tables,win(b),\+win(a)",
          graph + "win(X):-move(X,Y),tnot(win(Y)).")
    check(r"catch(setup_call_cleanup(true,win(b),assertz(closed)),"
          r"error(permission_error(cut,incomplete_table,win/1),_),R=blocked),"
          r"R==blocked,findall(x,closed,[x]),\+current_table(win(_),_)",
          graph + r":- dynamic closed/0. win(X):-move(X,Y),\+ other(Y). other(Y):-win(Y).")
    check(r"catch(p(_),error(permission_error(cut,incomplete_table,p/1),_),R=blocked),"
          r"R==blocked,\+current_table(p(_),_)",
          ":- table p/1. p(N):-p(M),garbage_collect,M<3,!,N is M+1. p(0).")
    # A later local commit stays inside its own delimiter. A cut on
    # an unreachable path never fires. A completed child can be tested.
    check(r"findall(X,p(X),[0,1,2,3]),dead,force,findall(Y,ok(Y),[1,2])",
          ":- table p/1,dead/0,force/0,ok/1,child/1. "
          "p(0). p(N):-p(M),call(!),((!,M<3)->N is M+1;fail). "
          "dead:-dead,fail,!. dead. force:-once(force). force. "
          "child(2). ok(N):-between(1,3,N),(child(N)*->true;N=1).")
    # The clauses of a table run again for a new answer, also where the call
    # holds a cyclic term.
    check(r"X=f(X),findall(N-Y,walk(X,N,Y),L),msort(L,[1-A,2-B,3-C]),"
          r"A==X,B==X,C==X,\+walk(X,4,_),Y=g(Y,Z),walk(Y,3,W),W==Y,var(Z)",
          ":- table walk/3. walk(X,1,X). walk(X,N,Y):-walk(X,M,Y),M<3,N is M+1.")
    check(r"open_string(':- table item/1.',S),load_files(user,[stream(S)]),close(S),"
          r"assertz(item(1)),assertz(item(1)),findall(N,item(N),[1]),"
          r"assertz(item(2)),findall(N,item(N),[1]),abolish_all_tables,"
          r"findall(N,(item(N),abolish_all_tables),L),msort(L,[1,2])")
    check(r"catch(p(_),stop,C=yes),C==yes,retractall(bad),"
          r"findall(V,p(V),L),msort(L,[1,2])",
          ":- dynamic bad/0. bad. :- table p/1. p(1). p(2):- (bad -> throw(stop); true).")
    check(r"findall(X-D,dist(a,X,D),L),msort(L,[a-3,b-1,c-2]),"
          r"catch(dist(a,b,1),error(uninstantiation_error(1),_),Seen=yes),Seen==yes",
          ":- table dist(_,_,min). dist(A,B,D):-e(A,B,D). "
          "dist(A,C,Z):-dist(A,B,X),e(B,C,Y),Z is X+Y. "
          "e(a,c,8). e(a,b,1). e(b,c,1). e(c,a,1).")
    check(r"findall(X-D,dist(X,D),L),msort(L,[a-4,b-6]),"
          r"findall(X-D,(dist(X,D),abolish_all_tables),R),msort(R,[a-4,b-6])",
          ":- table dist(index,max). dist(a,2). dist(b,6). dist(a,4). dist(b,3).")
    check(r"findall(X-S,reach(S,X),L),msort(L,[a-[a,b],b-[a,b]])",
          ":- table reach(lattice(join/3),_). join(A,B,C):-ord_union(A,B,C). "
          "reach([Y],X):-edge(X,Y). reach(S,X):-edge(X,Y),reach(S,Y). edge(a,b). edge(b,a).")
    check(r"findall(X,p(X),[b]),findall(Y,q(Y),[2])",
          ":- table p(first),q(lattice(maximum)). p(b). p(a). "
          "q(2). q(1). maximum(_,_,_):-fail.")
    check(r'fib(32,2178309),with_output_to(string(S),writeln(done)),S=="done\n"',
          ":- table fib/2 as variant. fib(N,V):- (N<2 -> V=N ;"
          " A is N-1,B is N-2,fib(A,X),fib(B,Y),V is X+Y).")
    check(r"sha_hash(abc,H,[algorithm(sha256)]),hash_atom(H,"
          r"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad),"
          r"sha_hash([97,98,99],H,[algorithm(sha256),encoding(octet)]),"
          r"sha_hash([0,955],L,[algorithm(sha256)]),string_codes(S,[0,955]),"
          r"sha_hash(S,L,[algorithm(sha256)]),"
          r"catch(sha_hash(abc,_,[algorithm(no)]),error(domain_error(algorithm,no),_),Bad=yes),"
          r"Bad==yes", ":- use_module(library(sha)).")
    # An equal number read from text does not retain the stored term.
    check(r"'$fast_record'(kept,H),number_codes(H,C),number_codes(N,C),H==N,"
          r"catch('$fast_recorded'(N,_),error(type_error(address,N),_),Bad=yes),"
          r"Bad==yes,'$fast_recorded'(H,kept)")
    records = ":- use_module(library(fastrw))."
    # External records from SWI-Prolog. The two variables of g/2 alias.
    check(r"string_codes(D,[98,9,3,1,13,2,11,1,103,1,0,1,0]),"
          r"fast_term_serialized(g(X,Y),D),X==Y,var(X),"
          r"fast_term_serialized(g(X,X),A),A==D,"
          r"fast_write_to_string(f(a),Bytes,[end]),"
          r"Bytes==[114,8,2,13,1,11,1,102,11,1,97,end]", records)
    check(r'X=f(X,A),T=t(X,A,[A|B],B,[],f(),"λ猫",-9223372036854775808,'
          r'123456789012345678901234567890,-0.75),fast_term_serialized(T,D),'
          r'fast_term_serialized(U,D),T=@=U,term_variables(U,[C,E]),C\==A,E\==B,'
          r'string_codes(Short,[114,7,2,13,1]),\+ fast_term_serialized(_,Short)', records)
    process = ":- use_module(library(process))."
    check(r'open_string("first(1). first(2).",S),peek_code(S,102),'
          r'load_files(user,[stream(S)]),is_stream(S),read(S,end_of_file),'
          r'close(S),\+is_stream(S),findall(N,first(N),[1,2]),'
          r'open_string([97,0,915],T),read_string(T,2,A),string_codes(A,[97,0]),'
          r'read_string(T,M,"Γ"),M==1,read_string(T,K,""),K==0,close(T)')
    check("open_string('',S),read_string(S,N,\"\"),N==0,close(S),"
          r"catch(load_files(user,[stream(S)]),error(existence_error(stream,_),_),Hit=yes),"
          r"Hit==yes,catch(open_string(123,_),error(type_error(string,123),_),Bad=yes),Bad==yes")
    check(r"process_create(path(true),[],[process(A)]),"
          r"process_create(path(false),[],[process(B)]),A\==B,"
          r"process_wait(B,exit(1)),process_wait(A,exit(0)),"
          r"catch(process_create(path(false),[],[]),error(process_error(_,exit(1)),_),Seen=yes),"
          r"Seen==yes", process)
    check(r"catch(process_create(path(no_such_petta_program),[],[]),"
          r"error(existence_error(source_sink,path(no_such_petta_program)),_),Seen=yes),"
          r"Seen==yes,catch(process_create(path(true),[],[bogus]),"
          r"error(domain_error(process_option,bogus),_),Bad=yes),Bad==yes", process)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        path = str(base / "terms").replace("'", "''")
        check(f"open('{path}',write,S,[type(binary)]),"
              "fast_write(S,X-X),fast_write(S,[a,b]),close(S),"
              f"open('{path}',read,R,[type(binary)]),"
              "fast_read(R,A-B),A==B,var(A),fast_read(R,[a,b]),"
              "fast_read(R,end_of_file),close(R)", records)
        destination = str(base / "child output").replace("'", "''")
        check(f"open('{destination}',write,Out),"
              rf"process_create(path(printf),['%s:%s','one two',['x',4]],"
              f"[cwd('{base}'),stdin(null),stdout(stream(Out)),stderr(null),process(P)]),"
              r"process_wait(P,exit(0)),close(Out)", process)
        if (base / "child output").read_bytes() != b"one two:x4":
            raise SystemExit("child arguments or stream redirection changed")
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
            seen = result.returncode, result.stdout, result.stderr
            assert seen == (0, "nowafterprogrammain", ""), result
            probes += 1
        # How a program ends: its status, what cleans up behind halt/0,1, which
        # is a ball that no recovery stops, and the goals of at_halt/1.
        for lines, status, output in [
                ([":- halt(256)."], 0, ""), ([":- halt(-1)."], 255, ""), ([":- halt(300)."], 44, ""),
                ([":- halt(int)."], 130, ""), ([":- halt(term)."], 143, ""),
                ([":- catch(halt(3), E, (print(E), nl)), write(x)."], 3, "unwind(halt(3))\n"),
                ([":- catch(halt(3), _, halt(4)), write(x)."], 4, ""),
                ([":- setup_call_cleanup(true, halt(3), (write(a), fail)), write(x)."], 3, "a"),
                ([":- setup_call_cleanup(true, halt(3), halt(4)), write(x)."], 3, ""),
                ([":- setup_call_cleanup(true, throw(x), halt(3)), write(x)."], 3, ""),
                ([":- setup_call_catcher_cleanup(true, halt(3), C, print(C)), write(x)."], 3,
                 "exception(unwind(halt(3)))"),
                ([":- findall(X, (member(X, [1,2]), print(X), X == 2, halt(3)), L), print(L)."], 3, "12"),
                ([":- \\+ halt(3), write(x)."], 3, ""),
                ([":- with_output_to(string(S), (write(lost), halt(3))), write(S)."], 3, ""),
                ([":- freeze(X, halt(3)), X = 1, write(x)."], 3, ""),
                ([":- transaction((assertz(foo(1)), halt(3)))."], 3, ""),
                (["foo :- halt(3).", ":- foo.", ":- write(x)."], 3, ""),
                ([":- initialization(halt(3)).", ":- write(b).", ":- write(c)."], 3, "bc"),
                ([":- initialization(halt(3)).", ":- write(b).", ":- halt(4)."], 4, "b"),
                ([":- at_halt(write(bye)).", ":- halt(3)."], 3, "bye"),
                ([":- at_halt(write(bye)).", ":- write(b)."], 0, "bbye"),
                ([":- at_halt(write(one)).", ":- at_halt(write(two)).", ":- halt."], 0, "onetwo"),
                ([":- at_halt(write(bye)).", ":- throw(unwind(abort)).", ":- write(x)."], 1, "bye"),
                ([":- at_halt(halt(5)).", ":- halt(3)."], 3, ""),
                ([":- at_halt((current_prolog_flag(exit_status, S), print(S))).", ":- halt(3)."], 3, "3"),
                # An end that was cancelled is one, unless halt/1 asked for it.
                ([":- at_halt((write(a), cancel_halt(no)))."], 0, "a"),
                # A system goal ends the program at once.
                (["c(G) :- setup_call_cleanup(true, catch(G, _, write(caught)), write(cleanup)).",
                  ":- at_halt(write(bye)).", ":- c('$end'(3)).", ":- write(x)."], 3, ""),
                ([":- module(m, [a/1]).", "a(B) :- catch(throw(unwind(abort)), B, '$unwound').",
                  ":- a(X), print(X)."], 0, "unwind(abort)")]:
            script.write_text("\n".join(lines) + "\n")
            result = subprocess.run([binary, "--lang", "prolog", "--profile", "swi", script.name], cwd=base,
                                    stdin=subprocess.DEVNULL, text=True, capture_output=True, timeout=30)
            seen = result.returncode, result.stdout, result.stderr
            assert seen == (status, output, ""), (lines, result)
            probes += 1
        # What asks for an answer goes where the answers go.
        check(r'print_message(query,format("a~w",[1]))', output="a1\n")
        script.write_text(":- autoload(lazy,[pick/1]).\n")
        (base / "lazy.pl").write_text(
            ":- module(lazy, [pick/1,hidden/0]).\n"
            ":- initialization(write(loaded)).\npick(a). pick(b). hidden.\n")
        check(r"current_predicate(pick/1),\+current_predicate(hidden/0),"
              r"findall(P-X,((P=one;P=two),pick(X)),[one-a,one-b,two-a,two-b]),"
              r"predicate_property(pick(_),imported_from(lazy)),\+current_predicate(hidden/0)",
              script, output="loaded")
        # clause/2,3 load a predicate only where a declaration names it, so
        # a program can still define a name that a library also provides.
        script.write_text("foo(X,Y) :- offset(X,Y).\n")
        for read in ("(clause(offset(_,_),_)->fail;true)",
                     "G=clause(offset(_,_),_,_),(G->fail;true)",
                     "G=clause(other:offset(_,_),_),(G->fail;true)"):
            check(f"{read},assertz(offset(a,b),R),foo(a,b),"
                  "clause(offset(X,Y),true,R),X-Y==a-b", script)
        for read in ("findall(X,clause(pick(X),true),[a,b])",
                     "G=clause(pick(b),true,_),G",
                     "findall(X,clause(other:pick(X),true),[a,b])"):
            script.write_text(":- autoload(lazy,[pick/1]).\n")
            check(f"{read},predicate_property(pick(_),static)", script, output="loaded")
        (base / "shades.pl").write_text(
            ":- module(shades,[parse/1,parse_goal/1,parse_seq/1,parse_action/1]).\n"
            "color(blue) --> [c]. tint(blue).\n"
            "parse(X) :- phrase(color(X),[c]).\n"
            "parse_goal(X) :- G=color(X),phrase(G,[c]).\n"
            "parse_seq(X) :- phrase((color(X),[d]),[c,d]).\n"
            "parse_action(X) :- phrase(({tint(X)},[c]),[c]).\n")
        script.write_text(":- use_module(shades).\ncolor(red) --> [c]. tint(red).\n")
        check(r"parse(blue),parse_goal(blue),parse_seq(blue),parse_action(blue),"
              r"shades:phrase(color(blue),[c]),shades:phrase(user:color(red),[c]),"
              r"phrase(color(red),[c]),catch(phrase(shades:_,[]),error(instantiation_error,_),true)",
              script)
        nested = base / "inner.pl"
        nested.write_text(":- prolog_load_context(file,F), assertz(loaded(F)),"
                          " first_solution(I,[where(I)],[]),writeln(I).\ninside(yes).\n")
        script.write_text(loading + ":- dynamic loaded/1.\n"
                          ":- prolog_load_context(file,P),"
                          f" first_solution(X,[(consult('{nested}'),where(X))],[]),"
                          " prolog_load_context(file,P),writeln(X).\nafter(yes).\n")
        check(f"after(yes),inside(yes),findall(F,loaded(F),['{nested}'])", script,
              output="fresh\nfresh\n")
        (base / "m λ.txt").write_bytes("aλ\r\n\nb".encode())
        script.write_text(":- use_module(library(readutil)).\n"
                          ":- prolog_load_context(directory,D),assertz(here(D)).\n")
        check(r'here(D),is_absolute_file_name(D),directory_file_path(D,"m λ.txt",Path),'
              r'absolute_file_name("m λ.txt",Path,[relative_to(D),access(read)]),'
              r'setup_call_cleanup(open(Path,read,F),'
              r'(read_line_to_string(F,"aλ"),read_line_to_string(F,""),'
              r'read_line_to_string(F,"b"),read_line_to_string(F,end_of_file)),close(F))',
              script)
    # What waits for a variable goes along with an exception, also through the
    # cleanups on its way.
    trace = "w(X) :- write(woken(X)), write(' '). q(X) :- write(X), write(' ')."
    for goal, output in [
            ("setup_call_catcher_cleanup(true,throw(g(X)),exception(g(Y)),Y=1)", "woken(1) woken(2) "),
            ("setup_call_cleanup(true,setup_call_cleanup(true,throw(g(X)),true),true)", "woken(2) "),
            ("setup_call_cleanup(true,true,throw(g(X)))", "woken(2) "),
            ("(setup_call_cleanup(true,member(_,[1,2]),throw(g(X))),!)", "woken(2) "),
            ("setup_call_cleanup(true,throw(g(X)),garbage_collect)", "woken(2) "),
            ("with_output_to(string(_),throw(g(X)))", "woken(2) "),
            ("snapshot(throw(g(X)))", "woken(2) ")]:
        check(f"freeze(X,w(X)),catch({goal},g(Z),true),Z=2", trace, output=output)
    check("freeze(X,w(X)),catch(setup_call_catcher_cleanup(true,throw(g(X)),exception(g(Y)),"
          "nb_setval(k,Y)),g(_),true),nb_getval(k,Z),Z=2", trace, output="woken(2) ")
    check(r"dif(X,1),catch(setup_call_cleanup(true,throw(g(X)),true),g(Z),true),\+Z=1,Z=2")
    # What the reason wakes runs after the cleanup, after a cut when all that
    # it discards is gone, and not at all if the call fails or raises.
    two = "member(_,[1,2])"
    for waiting, goal, output in [
            ("w(C)", "setup_call_catcher_cleanup(true,true,C,q(in)),q(out)", "in woken(exit) out "),
            ("w(C)", "(setup_call_catcher_cleanup(true,fail,C,q(in));q(out))", "in out "),
            ("w(C)", f"setup_call_catcher_cleanup(true,{two},C,q(in)),!,q(out)", "in woken(!) out "),
            ("w(C)", f"once(setup_call_catcher_cleanup(true,{two},C,q(in))),q(out)", "in woken(!) out "),
            ("w(C)", "catch(setup_call_catcher_cleanup(true,throw(a),C,q(in)),E,q(E))", "in a "),
            ("w(C)", "setup_call_catcher_cleanup(true,true,C,(q(in),fail)),q(out)", "in woken(exit) out "),
            ("w(C)", f"freeze(D,w(D)),setup_call_catcher_cleanup(true,setup_call_catcher_cleanup("
                     f"true,{two},C,q(in)),D,q(out)),!,q(end)", "in out woken(!) woken(!) end "),
            ("(w(C),fail)", "(setup_call_catcher_cleanup(true,true,C,q(in)),q(out);q(other))",
             "in woken(exit) other "),
            ("(w(C),fail)", f"(once(setup_call_catcher_cleanup(true,{two},C,q(in))),q(out);q(other))",
             "in woken(!) other "),
            ("(w(C),fail)", f"(setup_call_catcher_cleanup(true,{two},C,q(in))->q(then);q(else));q(other)",
             "in woken(!) other "),
            ("(w(C),fail)", "catch(setup_call_catcher_cleanup(true,throw(a),C,q(in)),E,q(E))", "in a "),
            ("(w(C),throw(b))", "catch((setup_call_catcher_cleanup(true,true,C,q(in)),q(out)),E,q(E))",
             "in woken(exit) b "),
            ("(w(C),throw(b))", f"catch((setup_call_catcher_cleanup(true,{two},C,q(in)),!,q(out)),E,q(E))",
             "in woken(!) b ")]:
        check(f"((freeze(C,{waiting}),{goal}))", trace, output=output)
    check("dif(C,exit),(setup_call_catcher_cleanup(true,true,C,q(in)),q(out);q(other))", trace,
          output="in other ")
    # The empty list is no goal, and no head either.
    check(r"\+clause([],_),\+retract([]),retractall([]),\+clause([],_)")
    check("""atom_length("abc",3),atom_length(12,2),atom_length([a,b],2),atom_chars("ab",[a,b]),"""
          """atom_codes("ab",[97,98]),atom_chars(A,"ab"),A==ab,atom_codes(B,"ab"),B==ab,"""
          """catch(char_code("a",_),error(type_error(character,"a"),_),true)""")
    for profile in ("iso", "iso-strict"):
        check(r'current_prolog_flag(bounded,false),"a"=[97],'
              r'catch((db_snapshot_scope(_,true),fail),error(existence_error(procedure,_),_),true),'
              r'X is 9223372036854775807+1,X==9223372036854775808',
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
    # A signal comes while half a term has been read. Its handler runs at once, and
    # nothing of the text is lost, whether the handler ends the reading or not.
    for ball, first, rest, term in [(False, b"ab", b"c. def. ", "abc"), (True, b"ab", b"c. def. ", "abc"),
                                    (True, b"a\xc3", b"\xa9. def. ", "a\u00e9")]:
        program = ("say(X) :- write(X), nl, flush_output. "
                   "noted(_) :- say(noted)" + (", throw(ball)" if ball else "") + ". "
                   "wait :- say(ready), " + ("read(_)" if ball else "true") + ". "
                   "go :- on_signal(usr1, _, noted), catch(wait, ball, true), read(X), read(Y), writeq(X-Y), nl.")
        with subprocess.Popen([binary, "--lang", "prolog", "--profile", "swi", "--query", "go, halt.", "-e", program],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
                              env={**os.environ, "LC_ALL": "C.UTF-8"}) as proc:
            clock = threading.Timer(30, proc.kill)
            clock.start()
            lines = [proc.stdout.readline()]
            proc.stdin.write(first)
            time.sleep(0.2)
            proc.send_signal(signal.SIGUSR1)
            lines.append(proc.stdout.readline())
            out, err = proc.communicate(rest)
            clock.cancel()
        assert (proc.returncode, lines, out.decode(), err) == (0, [b"ready\n", b"noted\n"], f"{term}-def\n", b""), (lines, out, err)
        probes += 1
    # A ball from the first handler does not lose the signal behind it.
    check("on_signal(usr1,_,first),on_signal(usr2,_,noted),on_signal(usr1,_,noted),on_signal(usr2,_,first),"
          "catch((sig_atomic(both),write(never)),ball,(write(caught),nl))",
          "noted(S) :- write(S), nl. first(S) :- noted(S), throw(ball). "
          "both :- current_prolog_flag(pid,P), process_kill(P,usr1), process_kill(P,usr2).",
          output="usr2\nusr1\ncaught\n")
    print(f"PASS: {probes} native SWI profile and ISO isolation checks")


if __name__ == "__main__":
    main()
