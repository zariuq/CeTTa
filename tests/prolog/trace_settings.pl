% Visibility and prompting are independent. Changing a list of ports
% commits its final mask only after every item has succeeded.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

law((current_predicate(system:'<meta-call>'/1),
     predicate_property(system:'<meta-call>'(_),dynamic),
     predicate_property(system:'<meta-call>'(_),built_in),
     predicate_property(system:'<meta-call>'(_),notrace),
     predicate_property(system:'<meta-call>'(_),number_of_clauses(N))),N,[0]).
law('<meta-call>'(throw(unexpected)),ok,[]).
law(prolog_debug(_),x,raises(instantiation_error)).
law(prolog_nodebug(10),x,raises(type_error(string,10))).
law(prolog_debug(typo),x,raises(domain_error(debug_topic,typo))).
law(prolog_nodebug('x*'),x,raises(domain_error(debug_topic,'x*'))).
law((prolog_debug("CHK_SECURE"),prolog_nodebug('chk_*'),prolog_nodebug('msg_*')),ok,[ok]).
law(setup_call_cleanup(prolog_debug(chk_secure),
      (member(X,[a,b]),garbage_collect,call_with_depth_limit(true,2,1)),
      prolog_nodebug(chk_secure)),X,[a,b]).
law((setup_call_cleanup(assertz(system:'<meta-call>'(recorded),Ref),
     findall(G,system:'<meta-call>'(G),Goals),erase(Ref)),\+system:'<meta-call>'(_)),Goals,[[recorded]]).
law((debug,current_prolog_flag(debug,X),debug_reset_from_class,current_prolog_flag(debug,Y)),
    X-Y,[true-false]).
law((thread_self(Me),thread_property(Me,debug(Original)),
     setup_call_cleanup(set_thread(Me,debug(false)),
       (set_thread(Me,debug_mode(true)),debug_reset_from_class,
        thread_property(Me,debug(X)),thread_property(Me,debug_mode(Y))),
       set_thread(Me,debug(Original)))),X-Y,[false-false]).

saved(G) :-
    '$visible'(V,V),'$leash'(L,L),prolog_skip_level(S,S),
    setup_call_cleanup(true,once(G),('$visible'(_,V),'$leash'(_,L),prolog_skip_level(_,S))).

law(saved((visible([]),leash([]),'$visible'(V,V),'$leash'(L,L))),V-L,[335-335]).
law(saved((visible(-all),'$visible'(V,V),leash(?(call)),\+visible(?(call)),
           visible(?(cut_call)),visible(?(exception)))),V,[320]).
law(saved((visible([-all,-exception,-cut,+half]),'$visible'(V,V),
           visible(?(redo)),\+visible(?(exit)),\+visible(?(unify)))),V,[45]).
law(saved((leash([-all,-exception,-cut,+full]),'$leash'(L,L),
           leash(?(exit)),\+leash(?(unify)))),L,[47]).
law(saved((visible([-all,-exception,-cut,+call]),visible(?(full)),\+visible(?(exit)))),ok,[ok]).
law(saved((visible([[-call],+unify]),visible(?(unify)),\+visible(?(call)))),ok,[ok]).
law(saved((visible([+unify| -call]),'$visible'(After,After))),After,[350]).
law(saved((leash([+unify,?(unify)]),leash(?(unify)))),ok,[ok]).
law(saved((leash(-call),visible(?(call)),\+leash(?(call)))),ok,[ok]).
law(saved((visible(-all),visible(-cut),visible(-exception),visible(+N))),N,[call]).
law(saved((leash(-all),leash(+_),'$leash'(N,N))),N,[321]).
law(saved((visible(+cut),visible(?(cut_exit)),visible(-cut),\+visible(?(cut_call)))),ok,[ok]).
law(visible(_),x,raises(instantiation_error)).
law(leash([+call|_]),x,raises(instantiation_error)).
law(visible(call),x,raises(type_error('+|-|?(Flag)',call))).
law(leash(+unknown),x,raises(domain_error(port_name,unknown))).
law(visible(?(missing)),x,raises(domain_error(port_name,missing))).
law(saved((catch(visible([+unify,bad]),error(type_error(_,bad),_),true),
           \+visible(?(unify)))),ok,[ok]).
law(saved((prolog_skip_level(_,3),prolog_skip_level(K,K))),K,[3]).
law(saved((prolog_skip_level(_,very_deep),prolog_skip_level(K,K))),K,[very_deep]).
law(saved((prolog_skip_level(_,redo_in_skip),prolog_skip_level(K,K))),K,[redo_in_skip]).
law(saved((prolog_skip_level(_,5),\+prolog_skip_level(6,bad),prolog_skip_level(5,5))),ok,[ok]).
law(prolog_skip_level(_,_),x,raises(instantiation_error)).
law(prolog_skip_level(_,-2),x,raises(domain_error(not_less_than_zero,-2))).
law(prolog_skip_level(_,no),x,raises(type_error(integer,no))).
law(saved((prolog_skip_level(_,2),visible(-call),
           thread_create((prolog_skip_level(very_deep,4),\+visible(?(call)),
                          visible(+call),leash(-exit)),T,[]),
           thread_join(T,true),\+visible(?(call)),leash(?(exit)),prolog_skip_level(2,2))),ok,[ok]).

:- initialization((check_laws(trace_settings),halt),main).
