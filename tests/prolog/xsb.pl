:- use_module(laws).
:- use_module(library(dialect/xsb)).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- table joined/1,unsettled/0.
joined(first).
joined(second).
unsettled :- tnot(unsettled).

law(fail_if(fail),ok,[ok]).
law(fail_if(true),ok,[]).
law(sk_not(joined(_)),ok,[]).
law(sk_not(joined(third)),ok,[ok]).
law((call_delays(sk_not(unsettled),D),D\==true),ok,[ok]).
% A collector may defer storage reclamation while the old handles
% are reachable. Inspect lookup before and after the clear as well.
law((abolish_all_tables,findall(X,joined(X),Xs),sort(Xs,L),
     gc_tables(N),integer(N),N>=0,current_table(joined(_),_),
     abolish_all_tables,gc_tables(M),integer(M),M>=0,\+current_table(joined(_),_)),
    L,[[first,second]]).
law((cputime(A),walltime(B),cputime(C),walltime(D),A>=0,B>=0,C>=A,D>=B),ok,[ok]).
law((thread_shared(shared_fact/1),assertz(shared_fact(a)),
     predicate_property(shared_fact(_),dynamic),retract(shared_fact(X))),X,[a]).
law(with_output_to(string(X),fmt_write('%s %d %f',fields(hello,2,1.5))),X,
    ["hello 2 1.500000"]).
law(with_output_to(string(X),fmt_write('%s %d',[hi,7])),X,["hi 7"]).
law(path_sysop(basename,'dir/a.b.txt',X),X,['a.b']).
law(path_sysop(extension,'dir/a.b.txt',X),X,[txt]).
law(path_sysop(dirname,'dir/a.b.txt',X),X,['dir/']).
law((path_sysop(cwd,D),path_sysop(isdir,D),\+path_sysop(isplain,D)),ok,[ok]).
law((xsb_set_prolog_flag(named_xsb_flag,17),current_prolog_flag(named_xsb_flag,V)),V,[17]).
law(compiler_options([spec_off,xpp_on]),ok,[ok]).
law(compiler_options([unknown]),ok,
    raises(type_error(oneof([singleton_warnings_off,optimize,allow_redefinition,xpp_on,spec_off]),unknown))).
law(timed_call(member(X,[a,b]),[max(1000,throw(late))]),X,[a]).
law(timed_call(true,[]),ok,raises(domain_error(timed_call_options,[]))).
law(timed_call(sleep(1),[max(10,throw(expired))]),ok,throws(expired)).
law(timed_call(timed_call(true,[max(500,throw(inner))]),[max(500,throw(outer))]),
    ok,raises(permission_error(nest,timed_goal,user:true))).
law(timed_call(timed_call(true,[max(500,throw(inner))]),[nesting,max(500,throw(outer))]),
    ok,[ok]).

% Names of flags that differ.
law(setup_call_cleanup(xsb_set_prolog_flag(unify_with_occurs_check,on),
                       (current_prolog_flag(occurs_check,F),(X=f(X)->R=unified;R=refused)),
                       xsb_set_prolog_flag(unify_with_occurs_check,off)),F-R,[true-refused]).
law(current_prolog_flag(occurs_check,F),F,[false]).
law(xsb_set_prolog_flag(unify_with_occurs_check,maybe),x,[]).
% The module user has the name usermod. What is imported from there can be defined later.
law((xsb_import(xsb_one:defined_later/1,usermod),assertz(user:defined_later(1)),
     xsb_one:defined_later(X),predicate_property(xsb_one:defined_later(_),imported_from(M))),X-M,[1-user]).
law((xsb_import(xsb_one:(joined/1,comes_later/2),usermod),findall(X,xsb_one:joined(X),L)),L,[[first,second]]).
law(xsb_import(xsb_one:_,usermod),x,raises(instantiation_error)).
law(xsb_import(xsb_one:nothing/1,no_such_module),x,raises(existence_error(xsb_module,no_such_module))).
law((xsb_import(xsb_two:append/3,lists),xsb_two:append(X,[c],[b,c])),X,[[b]]).

:- initialization((check_laws(xsb),halt),main).
