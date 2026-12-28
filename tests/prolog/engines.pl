% A retained query owns its progress. Receiving an answer makes a
% fresh copy of the template and leaves the continuation with its owner.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic event/1, datum/1.

next_or_end(E, V) :- ( engine_next(E, X) -> V=some(X) ; V=end ).
pull(E, Values) :-
    ( engine_next(E,X) -> Values=[X|Rest], pull(E,Rest)
    ; Values=[] ).
query(X) :- setup_call_cleanup(assertz(event(start)),
                               (engine_yield(entry), member(X,[a,b])),
                               assertz(event(stop))).
echo(X) :- engine_fetch(A), engine_yield(got(A)), engine_fetch(X).
nested(X) :-
    engine_create(N, member(N,[1,2]), Child),
    setup_call_cleanup(true, pull(Child,X), engine_destroy(Child)).

law(( engine_create(X,member(X,[a,b,a]),E), var(X), pull(E,L), var(X), engine_destroy(E) ),
    L, [[a,b,a]]).
law(( engine_create(X,member(X,[a,b]),E), \+ engine_next(E,b),
      engine_next(E,R), engine_destroy(E) ), R, [b]).
law(( engine_create(X,member(X,[a,b]),E),
      ( engine_next(E,a), fail ; true ), engine_next(E,R), engine_destroy(E) ), R, [b]).
law(( engine_create(X,(engine_yield(pre),X=last),E),
      next_or_end(E,A), next_or_end(E,B), next_or_end(E,C), engine_destroy(E) ),
    [A,B,C], [[some(pre),some(last),end]]).
law(( engine_create(X,(member(X,[one,two]),engine_yield(before(X))),E),
      pull(E,L), engine_destroy(E) ), L, [[before(one),one,before(two),two]]).
law(( engine_create(X,member(X,[a,b]),A), engine_create(Y,member(Y,[1,2]),B),
      engine_next(A,X1),engine_next(B,Y1),garbage_collect,
      engine_next(A,X2),engine_next(B,Y2),engine_destroy(B),engine_destroy(A) ),
    [X1,Y1,X2,Y2], [[a,1,b,2]]).
law(( engine_create(X,nested(X),E), engine_next(E,L), engine_destroy(E) ), L, [[1,2]]).

% Normal exhaustion, a rejected answer and a ball each advance the query.
law(( engine_create(X,member(X,[a,b]),E), engine_next_reified(E,R),
      engine_next_reified(E,S), engine_next_reified(E,T), engine_destroy(E) ),
    [R,S,T], [[the(a),the(b),no]]).
law(( engine_create(_,fail,E), engine_next_reified(E,no),
      engine_next_reified(E,throw(error(existence_error(engine,Seen),_))),
      E==Seen, is_engine(E), engine_destroy(E), \+ is_engine(E) ), x, [x]).
law(( engine_create(_,throw(problem(7)),E),
      catch(engine_next(E,_),Ball,true), engine_destroy(E) ), Ball, [problem(7)]).
law(( engine_create(X,(X=a ; throw(b)),E), engine_next_reified(E,R),
      engine_next_reified(E,S), engine_destroy(E) ), R-S, [the(a)-throw(b)]).
law(( engine_create(_,G,E), var(G),
      engine_next_reified(E,throw(error(instantiation_error,_))), engine_destroy(E) ), x, [x]).

% No work happens at creation. Closing a yielded query runs its cleanup.
law(( retractall(event(_)), engine_create(X,query(X),E), \+ event(_),
      engine_next(E,entry), findall(A,event(A),Before),
      engine_destroy(E), findall(A,event(A),After) ), Before-After, [[start]-[start,stop]]).
law(( retractall(event(_)), engine_create(X,query(X),E), engine_destroy(E),
      findall(A,event(A),L) ), L, [[]]).
law(( engine_create(X,echo(X),E), engine_post(E,one),
      catch(engine_post(E,two),error(permission_error(post_to,engine,Bad),_),true),
      E==Bad, engine_next(E,R), engine_post(E,three,S), engine_destroy(E) ),
    R-S, [got(one)-three]).
law(( engine_create(X,engine_fetch(X),E),
      engine_next_reified(E,throw(error(existence_error(term,delivery,Who),_))),
      E==Who, engine_destroy(E) ), x, [x]).
law(( engine_create(X,engine_fetch(X),E), engine_post(E,p(F,F),p(A,B)),
      A==B, A\==F, var(A), engine_destroy(E) ), x, [x]).
law(( engine_create(X,echo(X),E), \+ engine_post(E,one,got(two)),
      engine_post(E,last,R), engine_destroy(E) ), R, [last]).
law(( engine_create(X,engine_fetch(X),E), engine_post(E,kept),
      catch(engine_post(E,other,_),error(permission_error(post_to,engine,Bad),_),true),
      E==Bad, engine_next(E,R), engine_destroy(E) ), R, [kept]).
law(( engine_create(a,true,E), engine_next(E,a), \+ engine_post(E,ignored,_),
      engine_next_reified(E,throw(error(existence_error(engine,Seen),_))),
      E==Seen, engine_destroy(E) ), x, [x]).
law(( engine_create(_, (engine_fetch(X),throw(request(X))),E),
      catch(engine_post(E,one,_),Ball,true), engine_destroy(E) ), Ball, [request(one)]).

% Open answers, cycles, and residual constraints cross in either direction.
law(( engine_create(t(X,X),member(_,[1,2]),E),
      engine_next(E,t(A,B)), engine_next(E,t(C,D)),
      A==B, C==D, A\==C, A\==X, engine_destroy(E) ), x, [x]).
law(( engine_create(X,X=f(X),E), engine_next(E,T), garbage_collect,
      cyclic_term(T), T=f(T), var(X), engine_destroy(E) ), x, [x]).
law(( dif(X,b), engine_create(X,X=b,E), \+ engine_next(E,_), engine_destroy(E) ), x, [x]).
law(( engine_create(X,dif(X,b),E), engine_next(E,T), engine_destroy(E), \+ (T=b), T=ok ),
    T, [ok]).
law(( engine_create(X,engine_fetch(X),E), dif(A,b), engine_post(E,A,B),
      engine_destroy(E), \+ (B=b), B=ok, A=other ), B, [ok]).
law(( engine_create(X,(dif(X,b),engine_yield(X),X=ok),E),
      engine_next(E,T), \+ (T=b), T=a, engine_next(E,R), engine_destroy(E) ), T-R, [a-ok]).

% A caller keeps its own assignments and its own view of an open dynamic call.
law(( nb_setval(held,outer),
      engine_create(X,(nb_setval(held,inside),engine_yield(ready),nb_getval(held,X)),E),
      engine_next(E,ready), nb_getval(held,A), garbage_collect,
      engine_next(E,B), engine_destroy(E), nb_getval(held,C), nb_delete(held) ),
    [A,B,C], [[outer,inside,outer]]).
law(( retractall(datum(_)), engine_create(X,datum(X),E),
      assertz(datum(a)), assertz(datum(b)), engine_next(E,A),
      retract(datum(b)), assertz(datum(c)), garbage_collect_clauses,
      pull(E,L), findall(Y,datum(Y),Now), engine_destroy(E) ), A-L-Now, [a-[b]-[a,c]]).

% Names are shared with threads and queues. Handles survive as values
% after destruction, but confer no access to a later query.
law(engine_self(_), x, []).
law(is_engine(_), x, []).
law(( engine_create(X,engine_self(X),E), is_engine(E), blob(E,thread),
      engine_next(E,T), T==E, engine_destroy(E) ), x, [x]).
law(( engine_create(X,thread_self(X),E,[alias(named_query)]), E==named_query,
      engine_next(E,T), engine_destroy(E) ), T, [named_query]).
law(( engine_create(_,true,task), is_engine(task), engine_destroy(task),
      engine_create(X,X=2,task), engine_next(task,V),engine_destroy(task) ), V, [2]).
law(( engine_create(_,true,own),
      catch(engine_create(_,true,own),error(B,_),true), engine_destroy(own) ),
    B, [permission_error(create,engine,own)]).
law(( message_queue_create(busy_name),
      catch(engine_create(_,true,busy_name),error(B,_),true), message_queue_destroy(busy_name) ),
    B, [permission_error(create,engine,busy_name)]).
law(engine_create(_,true,main), x, raises(permission_error(create,engine,main))).
law(engine_create(_,true,wrong,[]), x, raises(uninstantiation_error(wrong))).
law(engine_create(_,true,_,[alias(7)]), x, raises(type_error(atom,7))).
law(engine_next(unknown_engine,_), x, raises(existence_error(engine,unknown_engine))).
law(engine_destroy(_), x, raises(instantiation_error)).
law(engine_post(unknown_engine,a), x, raises(existence_error(engine,unknown_engine))).
law(engine_next(123,_), x, raises(type_error(engine,123))).
law(engine_fetch(_), x, raises(existence_error(term,delivery,main))).
law(engine_yield(a), x, raises(permission_error(execute,vmi,'I_YIELD'))).

law(( engine_create(E,true,E), engine_next(E,R), R==E, engine_destroy(E) ), x, [x]).
law(( engine_create(z,(engine_self(Self),engine_destroy(Self)),E),
      engine_next_reified(E,throw(error(permission_error(destroy,engine,Bad),_))),
      E==Bad, engine_destroy(E) ), x, [x]).
law(( engine_create(_,true,E),
      findall(A,current_engine(A),Before), memberchk(E,Before),
      engine_next(E,_), findall(B,current_engine(B),After), \+memberchk(E,After),
      is_engine(E), \+engine_next(E,_), engine_destroy(E) ), x, [x]).
law(( engine_create(_,fail,idle), \+engine_next(idle,_),
      catch(message_queue_create(idle),error(B,_),true), engine_destroy(idle) ),
    B, [permission_error(create,message_queue,idle)]).
law(( engine_create(X,thread_get_message(X),E),
      thread_send_message(E,letter), message_queue_property(E,size(1)),
      \+is_message_queue(E), engine_next(E,R), engine_destroy(E) ), R, [letter]).
law(( engine_create(X,thread_get_message(X),named_box),
      thread_send_message(named_box,letter), thread_peek_message(named_box,Seen),
      engine_next(named_box,R), engine_destroy(named_box) ), Seen-R, [letter-letter]).
law(( engine_create(A,(engine_fetch(fixed);engine_fetch(A)),E),
      engine_post(E,other), engine_next_reified(E,throw(error(existence_error(term,delivery,H),_))),
      E==H, engine_destroy(E) ), x, [x]).
law(( engine_create(X,echo(X),E), L=link(L), engine_post(E,L,got(T)),
      cyclic_term(T), T=link(T), engine_post(E,ok,R), engine_destroy(E) ), R, [ok]).
law(( L=link(L), engine_create(X,X=L,E), engine_next(E,T), cyclic_term(T), T=link(T),
      engine_destroy(E) ), x, [x]).
law(( engine_create(X,member(X,[a,b]),E), \+ engine_next_reified(E,the(b)),
      engine_next_reified(E,R), engine_next_reified(E,no), engine_destroy(E) ), R, [the(b)]).
law(engine_create(_,true,_,[stack_limit(-1)]), x, raises(domain_error(not_less_than_zero,-1))).
law(engine_create(_,true,_,[stack_limit(wrong)]), x, raises(type_error(integer,wrong))).
law(engine_create(_,true,_,[stack_limit(_)]), x, raises(instantiation_error)).
law(( engine_create(_,true,worker), engine_destroy(worker),
      engine_create(Y,(Y=ready),worker,[alias(worker)]), engine_next(worker,A),
      engine_destroy(worker) ), A, [ready]).

% A retained handle is a root even when it is reached only through a
% request, a posted value, or a suspended search.
send_handle(Box) :- engine_create(leaf,true,E), thread_send_message(Box,E).
post_handle(Box) :-
    engine_create(leaf,true,E), engine_create(X,engine_fetch(X),T),
    engine_post(T,E), thread_send_message(Box,T).
share_cycle(Box) :-
    message_queue_create(Q), engine_create(X,thread_get_message(Q,X),E),
    thread_send_message(Q,E), thread_send_message(Box,Q).
hold_child(E) :-
    engine_create(leaf,true,C),
    engine_create(C,(engine_yield(started),true),E),
    engine_next(E,started).
churn :- forall(between(1,32,_), (engine_create(x,true,T), engine_destroy(T))), garbage_collect.
law(( message_queue_create(B), (send_handle(B),fail;true), churn,
      thread_get_message(B,H), engine_next(H,leaf), engine_destroy(H),
      message_queue_destroy(B) ), x, [x]).
law(( message_queue_create(B), (post_handle(B),fail;true), churn,
      thread_get_message(B,T), engine_next(T,H), engine_destroy(T),
      engine_next(H,leaf), engine_destroy(H), message_queue_destroy(B) ), x, [x]).
law(( message_queue_create(B), (share_cycle(B),fail;true), churn,
      thread_get_message(B,Q), thread_peek_message(Q,E), engine_next(E,V), E==V,
      engine_destroy(E), message_queue_destroy(Q), message_queue_destroy(B) ), x, [x]).
law(( hold_child(E), churn, engine_next(E,C), engine_destroy(E),
      engine_next(C,leaf), engine_destroy(C) ), x, [x]).
law(( engine_create(X, (X=2;X=3), E), engine_next(E,A),
      garbage_collect_clauses, churn, engine_next(E,B), engine_destroy(E) ), A-B, [2-3]).
law(( engine_create(X,(engine_yield(first),X=last),E),
      engine_next(E,first), churn, engine_next(E,V), engine_destroy(E) ), V, [last]).

law(( thread_self(Main), is_thread(Main), thread_property(Main, id(1)),
      thread_property(1, alias(Main)), thread_property(Main,engine(false)),
      thread_property(1, status(running)), \+ current_engine(Main) ), Main, [main]).
law(( engine_create(K,(engine_self(Self),thread_property(Self,thread(K))),E),
      thread_property(E,status(suspended)), \+ thread_property(E,thread(_)),
      thread_property(E,size(N)), integer(N), N>0,
      engine_next(E,Seen), \+ is_thread(E), is_engine(E), engine_destroy(E) ), Seen, [main]).
law(( engine_create(S, (thread_self(T),thread_property(T,status(S))),E,[alias(observed)]),
      thread_property(E,engine(true)), thread_property(E,alias(observed)),
      thread_property(E,detached(true)), thread_property(E,class(user)),
      engine_next(E,Status), engine_destroy(E) ), Status, [running]).
law(( engine_create(X,thread_get_message(X),E), thread_property(E,id(Id)),
      integer(Id), Id > 1, is_thread(Id), current_engine(Id), \+is_engine(Id),
      thread_send_message(Id,letter), engine_next(E,V), \+is_thread(Id), engine_destroy(E) ),
      V, [letter]).
law(( engine_create(a,true,alpha), engine_create(b,true,beta),
      findall(A,(thread_property(A,engine(true)),memberchk(A,[alpha,beta])),Found),
      msort(Found,Names),
      engine_destroy(alpha), engine_destroy(beta) ), Names, [[alpha,beta]]).
law(( current_prolog_flag(system_thread_id,Id) ->
        thread_property(main,system_thread_id(Id)), integer(Id), Id>0
    ; \+thread_property(main,system_thread_id(_)) ), x, [x]).
law(thread_property(unknown_worker,status(_)), x, raises(existence_error(thread,unknown_worker))).
law(thread_property(main,invalid), x, raises(domain_error(thread_property,invalid))).
law(thread_property(main,7), x, raises(type_error(thread_property,7))).
law(( \+is_thread(_), \+is_thread(0), \+is_thread(missing), \+is_thread(foo(1)) ), x, [x]).

% The current flags are copied at creation. A later change in either
% context must survive a yield without reaching the other context.
law(( current_prolog_flag(occurs_check,Old),
      setup_call_cleanup(set_prolog_flag(occurs_check,true),
          ( engine_create(B,(current_prolog_flag(occurs_check,F),
                             set_prolog_flag(occurs_check,error),engine_yield(F),
                             current_prolog_flag(occurs_check,B)),E),
            set_prolog_flag(occurs_check,false), engine_next(E,First),
            current_prolog_flag(occurs_check,M), engine_next(E,Second),
            current_prolog_flag(occurs_check,N), engine_destroy(E) ),
          set_prolog_flag(occurs_check,Old)) ), [First,M,Second,N], [[true,false,error,false]]).

% Local clauses are per query owner. A normal dynamic definition is
% shared, and each open call still uses its entry generation.
:- thread_local local_fact/1.
local_values(Xs) :- findall(X,local_fact(X),Xs).
private_rows(A,B) :-
    assertz(local_fact(a)), asserta(local_fact(b)), assertz(local_fact(a)),
    local_values(A), engine_yield(rows(A)),
    retract(local_fact(b)), garbage_collect_clauses, local_values(B).
law(( retractall(local_fact(_)), assertz(local_fact(main)),
      engine_create(Y,(local_values(Y)),E), engine_next(E,First),
      engine_destroy(E), local_values(Last) ), First-Last, [[]-[main]]).
law(( engine_create(V,private_rows(_,V),E), engine_next(E,rows(Before)),
      assertz(local_fact(second)), garbage_collect_clauses, local_values(Main),
      engine_next(E,After), engine_destroy(E), local_values(Left) ),
    [Before,Main,After,Left], [[[b,a,a],[main,second],[a,a],[main,second]]]).
law(( engine_create(C,(assertz(local_fact(c)),predicate_property(local_fact(_),number_of_clauses(C)),
                        retractall(local_fact(_)),\+local_fact(_)),E),
      engine_next(E,Count), engine_destroy(E), local_values(Xs) ), Count-Xs, [1-[main,second]]).
law(( engine_create(X, (assertz(local_fact(child)),engine_create(Z,local_values(Z),G),
                          engine_next(G,X),engine_destroy(G)),E),
      engine_next(E,R), engine_destroy(E) ), R, [[]]).
law(( assertz(local_fact(kept),H),
      engine_create(_,erase(H),E),
      engine_next_reified(E,throw(error(permission_error(access,thread_local_clause,Ref),_))),
      H==Ref, engine_destroy(E), clause(local_fact(kept),true,H), erase(H) ), x, [x]).
law(( engine_create(H,(assertz(local_fact(private),H),engine_yield(H)),E),
      engine_next(E,Ref),
      catch(clause(local_fact(_),true,Ref),error(permission_error(access,thread_local_clause,R),_),true),
      R==Ref, engine_destroy(E), \+clause(local_fact(_),true,Ref) ), x, [x]).
law(( engine_create(H,assertz(local_fact(private),H),E), engine_next(E,Ref),
      clause_property(Ref,erased), engine_destroy(E) ), x, [x]).
law(( engine_create(Y, (assertz(local_fact(a)), assertz(local_fact(b)),
                        findall(P,(nth_clause(local_fact(_),_,R),clause(local_fact(P),true,R)),Y)), E),
      engine_next(E,L),engine_destroy(E) ), L, [[a,b]]).
law(( engine_create(X, (transaction(assertz(local_fact(inside))),local_values(X)),E),
      engine_next(E,Inside),engine_destroy(E),local_values(Outside) ),
    Inside-Outside, [[inside]-[main,second]]).
law(abolish(local_fact/1), x, raises(permission_error(modify,thread_local_procedure,local_fact/1))).
law(( assertz(filled_scope(1)),catch(thread_local(filled_scope/1),error(B,_),true),
      retract(filled_scope(1)) ), B, [permission_error(modify,static_procedure,filled_scope/1)]).

% An inherited override is captured at creation. New declarations are
% visible through the default until this execution makes its own change.
read_setting(Name,V) :- ( current_prolog_flag(Name,W) -> V=W ; V=absent ).
in_engine(Result,Goal,Value) :-
    setup_call_cleanup(engine_create(Result,Goal,E),engine_next(E,Value),engine_destroy(E)).
setting_rows(Name,Rows) :-
    findall(S-V-A-T,('$current_prolog_flag'(N,V,S,A,T),N==Name),Rows).
law(( create_prolog_flag(e_kind,a,[type(oneof([a,b,c]))]),
      engine_create(Y,(current_prolog_flag(e_kind,A), set_prolog_flag(e_kind,b),
                       engine_yield(A), setting_rows(e_kind,Y)),E),
      set_prolog_flag(e_kind,c),engine_next(E,X),engine_next(E,L),engine_destroy(E),
      setting_rows(e_kind,Main) ), X-L-Main,
    [a-[local-b-write-oneof([a,b,c])]-[local-c-write-oneof([a,b,c])]]).
law(( create_prolog_flag(e_live,first,[]),engine_create(X,read_setting(e_live,X),E),
      create_prolog_flag(e_live,second,[]),engine_next(E,V),engine_destroy(E) ), V, [second]).
% A nested engine takes the main flag environment. An option changed
% inside its creator is still there when the creator resumes.
law(( create_prolog_flag(e_nested,base,[]),
      in_engine(R,(set_prolog_flag(e_nested,own),
                   in_engine(Z,read_setting(e_nested,Z),Inside),
                   read_setting(e_nested,After), R=Inside-After),C),
      read_setting(e_nested,P) ), C-P, [base-own-base]).
law(( create_prolog_flag(e_decl,base,[]),
      in_engine(R,(set_prolog_flag(e_decl,preset),create_prolog_flag(e_decl,new,[]),
                   read_setting(e_decl,R)),C),
      read_setting(e_decl,P) ), C-P, [new-new]).
law(( in_engine(R,(create_prolog_flag(e_private,local,[local(true)]),
                   in_engine(Z,read_setting(e_private,Z),Inner),
                   read_setting(e_private,After), R=Inner-After),C),
      read_setting(e_private,P) ), C-P, [absent-local-absent]).
law(( in_engine(R,(set_prolog_flag(e_implicit,one),set_prolog_flag(e_implicit,two),
                   read_setting(e_implicit,R)),C),
      read_setting(e_implicit,P) ), C-P, [two-one]).
law(( create_prolog_flag(e_shared,one,[shared(true)]),
      engine_create(X,read_setting(e_shared,X),E),
      set_prolog_flag(e_shared,two),engine_next(E,V),engine_destroy(E),
      in_engine(ok,set_prolog_flag(e_shared,three),ok),setting_rows(e_shared,Rows) ),
    V-Rows, [two-[global-three-write-atom]]).
law(push_prolog_flag(e_shared,other), x, raises(permission_error(push,prolog_flag,e_shared))).
law(create_prolog_flag(f_bad,one,[local(true),shared(true)]), x,
    raises(domain_error(prolog_flag_option,[local(true),shared(true)]))).
law(create_prolog_flag(f_bad,one,[shared(foo)]), x, raises(type_error(bool,foo))).
law(create_prolog_flag(f_bad,one,[local(foo)]), x, raises(type_error(bool,foo))).
law(( push_prolog_flag(e_pushed,first),
      engine_create(X,(catch(pop_prolog_flag(e_pushed),error(Formal,_),true),
                        read_setting(e_pushed,V),X=Formal-V),E),
      pop_prolog_flag(e_pushed), engine_next(E,Seen), engine_destroy(E),
      read_setting(e_pushed,Left) ), Seen-Left, [existence_error(pushed_flag,e_pushed)-first-absent]).
law(( create_prolog_flag(e_term,pair(a,b),[local(true),type(term)]),
      create_prolog_flag(e_top,hi,[local(true)]),
      engine_create(X,(read_setting(e_term,U),read_setting(e_top,W),X=U-W),E),
      set_prolog_flag(e_term,pair(c,d)),set_prolog_flag(e_top,bye),garbage_collect,
      engine_next(E,R),engine_destroy(E),read_setting(e_term,V),read_setting(e_top,M) ),
    R-V-M, [pair(a,b)-hi-pair(c,d)-bye]).
law(( current_prolog_flag(stack_limit,Outer),
      engine_create(X,(current_prolog_flag(stack_limit,N),set_prolog_flag(stack_limit,33554432),
                       engine_yield(N),current_prolog_flag(stack_limit,X)),E,[stack_limit(16777216)]),
      engine_next(E,A),current_prolog_flag(stack_limit,Outer),
      engine_next(E,B),engine_destroy(E),current_prolog_flag(stack_limit,Outer) ), A-B,
    [16777216-33554432]).
law(( flag(e_counter,_,1),
      in_engine(W,flag(e_counter,W,W+1),Child),flag(e_counter,Seen,Seen) ),
    Child-Seen, [1-2]).

% Reader syntax follows the named module. A query created earlier
% starts its next read with the then-current module settings.
law(( current_prolog_flag(e_text:double_quotes,Q),
      current_prolog_flag(double_quotes,User),
      engine_create(R, (current_prolog_flag(e_text:double_quotes,V),
                        read_term_from_atom('"ab"',X,[module(e_text)]),R=V-X), E),
      set_prolog_flag(e_text:double_quotes,atom),
      engine_next(E,Seen),engine_destroy(E),
      current_prolog_flag(double_quotes,User),
      read_term_from_atom('"ab"',A,[double_quotes(codes),module(e_text)]),
      read_term_from_atom('"ab"',B,[module(e_text),double_quotes(codes)]),
      set_prolog_flag(e_text:double_quotes,Q) ), Seen-A-B, [atom-ab-[97,98]-[97,98]]).
law(( current_prolog_flag(double_quotes,Q),
      setup_call_cleanup(true,
           ( in_engine(ok,set_prolog_flag(double_quotes,chars),ok),
             read_term_from_atom('"ab"',V,[]) ),
           set_prolog_flag(double_quotes,Q)) ), V, [[a,b]]).
law(( current_prolog_flag(e_vars:var_prefix,Q),
      set_prolog_flag(e_vars:var_prefix,true),current_prolog_flag(e_vars:var_prefix,Prefix),
      read_term_from_atom('X',X,[module(e_vars)]),read_term_from_atom('X',Y,[module(e_vars),var_prefix(false)]),
      var(Y),set_prolog_flag(e_vars:var_prefix,Q) ), Prefix-X, ['_'-'X']).
law(( set_prolog_flag(e_vars:var_prefix,'?'),
      read_term_from_atom('f(?name,X,?name,?_,?_,_x)',T,[module(e_vars),variable_names(Vars)]),
      T=f(A,B,C,D,F,G), A==C, D\==F, var(D),var(F),Vars=['?name'=A],
      set_prolog_flag(e_vars:var_prefix,false) ), B-G, ['X'-'_x']).
law(( read_term_from_atom('?x=?y',X,[var_prefix('?'),variable_names(Vars)]),
      X=(A=B),A\==B,Vars=['?x'=A,'?y'=B] ), x, [x]).
law(read_term_from_atom('?',X,[var_prefix('?')]), X, ['?']).
law(read_term_from_atom('abc',X,[var_prefix('.')]), X, raises(domain_error(var_prefix,'.'))).
law(set_prolog_flag(e_vars:var_prefix,abc), x, raises(domain_error(var_prefix,abc))).

% Reservation fixes occurrence order. Visibility begins at publication.
% A private read sees its own edits over the public state at entry.
all_data(Xs) :- findall(X, datum(X), Xs).
elsewhere(G) :- in_engine(ok,G,ok).
outside_data(Xs) :- in_engine(Y,all_data(Y),Xs).
seed_data :- retractall(datum(_)), assertz(datum(a)).
law(( seed_data,
      transaction((assertz(datum(b)),outside_data(B),all_data(I))),all_data(A) ),
    B-I-A, [[a]-[a,b]-[a,b]]).
law(( seed_data, transaction((retract(datum(a)),outside_data(B),all_data(I))),all_data(A) ),
    B-I-A, [[a]-[]-[]]).
law(( seed_data,
      \+ transaction((assertz(datum(b)), elsewhere(assertz(datum(c))), fail)),
      all_data(R) ), R, [[a,c]]).
law(( seed_data,
      transaction(( assertz(datum(b)), elsewhere(assertz(datum(c))), all_data(T),
                    asserta(datum(front)), assertz(datum(b)), outside_data(B) )),
      all_data(C) ), T-B-C, [[a,b]-[a,c]-[front,a,b,c,b]]).
law(( seed_data,
      snapshot(( elsewhere(retract(datum(a))), all_data(T), outside_data(U) )),
      all_data(C) ), T-U-C, [[a]-[]-[]]).
law(( seed_data, \+ transaction((elsewhere(transaction(assertz(datum(b)))), fail)),
      all_data(C) ), C, [[a,b]]).
% The last insertion is retired while the outer writer is still active.
% The other engine's identical insertion has its own publication and lifetime.
law(( retractall(datum(_)), assertz(datum(same),First),
      \+ transaction(( assertz(datum(same),Private),
                       in_engine(R,transaction(assertz(datum(same),R)),Committed),
                       assertz(datum(same),Tail), erase(Tail),
                       nb_setval(held_rows,refs(Private,Committed,Tail)), fail )),
      garbage_collect_clauses, garbage_collect,
      nb_getval(held_rows,refs(Gone,Live,Last)), nb_delete(held_rows),
      \+ erase(Gone), \+ erase(Last), First\==Live,
      findall(Ref,clause(datum(same),true,Ref),[First,Live]),
      erase(Live), assertz(datum(same),New), New\==Live, \+ erase(Live),
      findall(Ref,clause(datum(same),true,Ref),[First,New]) ), ok, [ok]).
law(( seed_data,
      transaction(( assertz(datum(x)), elsewhere((retractall(datum(_)),assertz(datum(c)))),
                    all_data(I), assertz(datum(z)) )), all_data(A) ),
    I-A, [[a,x]-[x,c,z]]).
law(( seed_data, assertz(datum(same)), assertz(datum(same)),
      transaction(( assertz(datum(early)), elsewhere(assertz(datum(late))),
                    engine_create(X,datum(X),E), engine_next(E,First) )),
      garbage_collect_clauses, pull(E,Rest), engine_destroy(E), all_data(After) ),
    First-Rest-After, [a-[same,same,late]-[a,same,same,early,late]]).
law(( seed_data, transaction((assertz(datum(b)), (transaction((retract(datum(b)),fail));true),
                                all_data(T),retract(datum(b)),all_data(U))),
      all_data(A) ), T-U-A, [[a,b]-[a]-[a]]).
law(( seed_data,
      transaction(( asserta(datum(b)), elsewhere(retractall(datum(_))), garbage_collect_clauses,
                    elsewhere((asserta(datum(c)),garbage_collect_clauses)), all_data(T) )),
      all_data(C) ), T-C, [[b,a]-[c,b]]).
law(( seed_data, member(W,[transaction,snapshot]),
      engine_create(ok,call(W,(assertz(datum(never)),engine_yield(start))),E),
      engine_next_reified(E,throw(error(permission_error(execute,vmi,'I_YIELD'),_))),
      engine_destroy(E), all_data(C) ), C, [[a],[a]]).

% An explicit SWI reference identifies one occurrence. A scan still
% uses its entry revision, and erased reports public membership.
law(( seed_data,
      transaction((assertz(datum(b),Ref),clause_property(Ref,erased),
                   in_engine(Items, (all_data(Items),clause(datum(b),true,Ref),
                                     nth_clause(datum(_),2,Ref)), Seen))),
      \+clause_property(Ref,erased), all_data(After) ), Seen-After, [[a]-[a,b]]).
law(( seed_data,
      transaction((assertz(datum(b),Ref),elsewhere(erase(Ref)),all_data(I))),
      \+erase(Ref), all_data(A) ), I-A, [[a]-[a]]).
law(( seed_data,
      transaction((assertz(datum(b),Ref),
                   elsewhere(\+transaction((erase(Ref),fail))),all_data(I))),
      all_data(A) ), I-A, [[a,b]-[a,b]]).
law(( seed_data, clause(datum(a),true,Ref),
      transaction((erase(Ref), \+datum(a), clause(datum(a),true,Ref),
                   \+clause_property(Ref,erased),erase(Ref))),
      clause_property(Ref,erased), \+clause(datum(a),true,Ref) ), x, [x]).
law(( seed_data, clause(datum(a),true,Ref),
      transaction((elsewhere(erase(Ref)),datum(a),\+clause(datum(a),true,Ref),
                   clause_property(Ref,erased),retract(datum(a)),all_data(I))),
      all_data(A) ), I-A, [[]-[]]).
law(( seed_data,transaction((assertz(datum(b),R),
      transaction((erase(R),clause(datum(b),true,R))),\+datum(b))),
      \+clause(datum(b),true,R),all_data(A) ), A, [[a]]).
law(( seed_data, transaction((transaction(assertz(datum(b),R)),erase(R),
                               \+clause(datum(b),true,R))),all_data(A) ), A, [[a]]).
law(( seed_data,
      transaction(( assertz(datum(b)),assertz(datum(c)),
                    findall(X,(datum(X),(X==a -> retractall(datum(_)) ; true)),L),
                    all_data(Inside) )),
      all_data(After) ), L-Inside-After, [[a,b,c]-[]-[]]).

% Explicit publication cannot outlive an atomic callback, but it can
% suspend inside a cleanup's protected goal.
law(( member(G,[with_mutex(reading,engine_yield(x)),
                 with_output_to(string(_),engine_yield(x)),
                 setup_call_cleanup(engine_yield(x),true,true),
                 setup_call_cleanup(true,true,engine_yield(x)),
                 sig_atomic(engine_yield(x))]),
      engine_create(ok,G,E),
      engine_next_reified(E,throw(error(permission_error(execute,vmi,'I_YIELD'),
                                         context('$engines':'$engine_yield'/2,'not an engine')))),
      engine_destroy(E) ), done, [done,done,done,done,done]).
law(( engine_create(ok,setup_call_cleanup(true,engine_yield(inside),true),E),
      pull(E,L),engine_destroy(E) ), L, [[inside,ok]]).

% Check the constraint once under the commit lock. It sees the proposed
% edits over the public state at the time the lock was acquired.
law(( seed_data,
      transaction((assertz(datum(b)),elsewhere(assertz(datum(c))),all_data(T)),
                  (all_data(U),elsewhere(assertz(datum(d))),all_data(V),assertz(datum(e))),gate),
      all_data(C) ), T-U-V-C, [[a,b]-[a,b,c]-[a,b,c]-[a,b,c,d,e]]).
law(( seed_data,
      transaction((assertz(datum(b)),elsewhere(assertz(datum(c))),
                   transaction((assertz(datum(d)),all_data(I)),all_data(J),inner),all_data(K)),
                  all_data(H),outer), all_data(C) ),
    I-J-K-H-C, [[a,b,d]-[a,b,d]-[a,b,d]-[a,b,c,d]-[a,b,c,d]]).
law(( seed_data,
      transaction(( member(X,[one,two]),assertz(datum(X)) ),
                  ( member(Y,[three,four]),with_mutex(gate,assertz(datum(Y))) ),gate),
      all_data(A) ), X-Y-A, [one-three-[a,one,three]]).
law(( seed_data,
      \+transaction((member(X,[one,two]),assertz(datum(X))),X==two,gate),
      all_data(A) ), A, [[a]]).
law(( seed_data, \+transaction((retract(datum(a)),elsewhere(assertz(datum(race)))),
                              (assertz(datum(b)),\+datum(race)),gate),
      all_data(A) ), A, [[a,race]]).
law(( seed_data,catch(transaction(assertz(datum(x)),(assertz(datum(y)),throw(no)),gate),
                       no,true),all_data(A),elsewhere(with_mutex(gate,true)) ), A, [[a]]).
law(( seed_data,
      transaction((asserta(datum(x)),C=(garbage_collect,assertz(datum(y)))),C,gate),
      all_data(A) ), A, [[x,a,y]]).
law(transaction(fail,_,_), x, raises(instantiation_error)).
law(transaction(fail,_,bad(mutex)), x, raises(type_error(mutex,bad(mutex)))).
law(transaction(true,_,gate), x, raises(instantiation_error)).
law(transaction(true,4,gate), x, raises(type_error(callable,4))).
law(transaction_updates(_), x, []).
law(( seed_data,clause(datum(a),true,Old),
      transaction(( assertz(datum(x),X), asserta(datum(y),Y), erase(Old),
                    transaction_updates(P),select(erased(Old),P,[assertz(X),asserta(Y)]),
                    erase(X),transaction_updates(Q),select(erased(Old),Q,[asserta(Y)]) )),
      all_data(A) ), A, [[y]]).
law(( seed_data,
      transaction(( assertz(datum(x),X),
                    snapshot((transaction_updates([]),erase(X),transaction_updates([erased(X)]))),
                    transaction_updates([assertz(X)]),
                    transaction((assertz(datum(y),Y),transaction_updates([assertz(Y)]))),
                    transaction_updates([assertz(X),assertz(Y)]) )),
      all_data(A) ), A, [[a,x,y]]).
law(( seed_data, transaction((assertz(datum(x),R),garbage_collect),
                             (transaction_updates([assertz(R)]),assertz(datum(y))),gate),
      clause(datum(x),true,R),all_data(A) ), A, [[a,x,y]]).

law(( seed_data,
      transaction((assertz(datum(first)),garbage_collect,assertz(datum(second))),
                  (assertz(datum(third)),garbage_collect,assertz(datum(last))),gate),
      all_data(Out),elsewhere(with_mutex(gate,true)) ),
    Out, [[a,first,second,third,last]]).
law(( seed_data,
      \+transaction((assertz(datum(before)),garbage_collect,assertz(datum(temporary))),
                    (garbage_collect,fail),gate),
      all_data(Out),elsewhere(with_mutex(gate,true)) ), Out, [[a]]).

:- initialization((check_laws(engines),halt),main).
