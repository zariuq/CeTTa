% Parameters of each execution. The names, areas, units and order of
% observations are public. A worker does not change its caller's settings.
:- use_module(laws).
:- use_module(library(lists)).
:- multifile user:message_hook/3.
:- dynamic warned/1.
:- discontiguous law/3.

user:message_hook(deprecated(set_prolog_stack(K,limit)),warning,_) :- assertz(warned(K)).
property_key(P,Key) :- functor(P,Key,1).
all_keys(Keys) :- findall(K-S,(prolog_stack_property(S,P),property_key(P,K)),Keys).
law(all_keys(Keys),Keys,
    [[limit-local,limit-global,limit-trail,spare-local,spare-global,spare-trail,
      min_free-local,min_free-global,min_free-trail,low-local,low-global,low-trail,
      factor-local,factor-global,factor-trail]]).
law((findall(S,prolog_stack_property(S,limit(_)),L),findall(K,warned(K),Ks)),L-Ks,
    [[local,global,trail]-[local,global,trail]]).
law((current_prolog_flag(stack_limit,N),findall(S,prolog_stack_property(S,limit(N)),L)),L,
    [[local,global,trail]]).
law(prolog_stack_property(not_a_stack,_),ok,[]).
law(prolog_stack_property(_,foo(_)),ok,[]).
law(prolog_stack_property(global,factor(1,2)),ok,[]).
law(prolog_stack_property(local,bad),ok,[]).

with_value(S,K,V,G) :-
    Old =.. [K,_],prolog_stack_property(S,Old),New =.. [K,V],
    setup_call_cleanup(set_prolog_stack(S,New),G,set_prolog_stack(S,Old)).
law(with_value(local,low,17+4,prolog_stack_property(local,low(X))),X,[21]).
law(with_value(trail,min_free,1000,prolog_stack_property(trail,min_free(X))),X,[1000]).
law(with_value(global,spare,1024,prolog_stack_property(global,spare(X))),X,[1024]).
law(with_value(global,factor,0,prolog_stack_property(global,factor(X))),X,[0]).
law(with_value(global,factor,-1,prolog_stack_property(global,factor(X))),X,[-1]).
law(with_value(local,limit,1200000000,
     (prolog_stack_property(trail,limit(X)),current_prolog_flag(stack_limit,X))),X,[1200000000]).
law(set_prolog_stack(local,_),ok,raises(instantiation_error)).
law(set_prolog_stack(_,low(9)),ok,raises(existence_error(stack,_))).
law(set_prolog_stack(unknown,factor(3)),ok,raises(existence_error(stack,unknown))).
law(set_prolog_stack(42,low(4)),ok,raises(existence_error(stack,42))).
law(set_prolog_stack(local,foo(7)),ok,raises(domain_error(stack_parameter,foo))).
law(set_prolog_stack(local,factor(2,3)),ok,[]).
law(set_prolog_stack(local,bad),ok,[]).
law(set_prolog_stack(local,factor(_)),ok,raises(instantiation_error)).
law(set_prolog_stack(global,factor(2.5)),ok,raises(type_error(integer,2.5))).
law(set_prolog_stack(global,factor(2147483648)),ok,raises(representation_error(int(2147483648)))).
law(set_prolog_stack(x,foo(bad)),ok,raises(type_error(evaluable,bad/0))).
law(set_prolog_stack(trail,low(-3+2)),ok,raises(domain_error(not_less_than_zero,-1))).
law((prolog_stack_property(global,low(Old)), set_prolog_stack(global,low(1<<90)),
     prolog_stack_property(global,low(New)), set_prolog_stack(global,low(Old)), New > Old), ok, [ok]).
law(set_prolog_stack(global,limit(100)),ok,raises(permission_error(limit,stacks,100))).
law((prolog_stack_property(global,factor(Old)),
     catch(set_prolog_stack(global,factor(2147483648)),_,true), prolog_stack_property(global,factor(New)),
     Old==New),ok,[ok]).

worker :-
    prolog_stack_property(global,factor(A)),
    set_prolog_stack(global,factor(9)), garbage_collect,
    prolog_stack_property(global,factor(B)), thread_send_message(main,parameters(A,B)).
independent(Child,Worker,Engine,Parent) :-
    thread_create(worker,T,[]),thread_join(T,true),
    thread_get_message(main,parameters(Child,Worker),[timeout(4)]),
    setup_call_cleanup(engine_create(X,prolog_stack_property(global,factor(X)),H),
                       once(engine_next(H,Engine)), engine_destroy(H)),
    prolog_stack_property(global,factor(Parent)).
law((prolog_stack_property(global,factor(Default)),
     with_value(global,factor,5,independent(Default,9,Default,5)),
     prolog_stack_property(global,factor(Default))),ok,[ok]).

:- initialization((check_laws(stack_parameters),halt)).
