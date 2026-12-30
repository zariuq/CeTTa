% Observable ownership, visibility and progress of independent goals.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(process)).
:- use_module(library(thread)).
:- discontiguous law/3.
:- dynamic shared/1.
:- thread_local local/1.

receive(X) :- thread_get_message(main,X,[timeout(3)]).
event(X) :- thread_send_message(main,X).
worker(G,S) :- thread_create(G,T), thread_join(T,S).
% Turning off a capability is a session operation. No live execution
% may lose it, and an exhausted handle no longer needs it.
law(( current_prolog_flag(threads,true),current_prolog_flag(engines,true),
      '$current_prolog_flag'(threads,true,_,write,boolean) ),x,[x]).
law(( thread_create(thread_get_message(go),T),
      catch(set_prolog_flag(threads,false),error(F,_),true),
      thread_send_message(T,go),thread_join(T),current_prolog_flag(threads,true) ),
    F,[permission_error(modify,flag,threads)]).
law(( engine_create(X,member(X,[a,b]),H),engine_next(H,a),
      catch(set_prolog_flag(threads,false),error(F,_),true),
      engine_next(H,b),engine_destroy(H) ), F,[permission_error(modify,flag,threads)]).
law(set_prolog_flag(threads,bad), x, raises(type_error(bool,bad))).
law(( setup_call_cleanup(set_prolog_flag(threads,false),
            (current_prolog_flag(threads,false),
             catch(thread_create(true,_),error(F,_),true),
             catch(engine_create(_,true,_),error(G,_),true)),
            set_prolog_flag(threads,true)),
      worker(true,true) ), F-G, [permission_error(create,thread,user:true)-resource_error(memory)]).

worker_id :-
    thread_self(Self), thread_property(Self,id(Id)), thread_property(Self,engine(false)),
    thread_property(Self,class(user)), \+engine_self(_),
    event(identity(Self,Id)).
law(( thread_create(worker_id,T), blob(T,thread), \+is_engine(T),
      receive(identity(A,Id)), A==T, integer(Id), Id>1,
      thread_join(T,R), \+is_thread(T) ), R, [true]).
law(( thread_create(worker_id,T,[alias(answerer)]),receive(identity(A,N)),
      thread_property(T,alias(answerer)),thread_join(N,R) ), T-A-R, [answerer-answerer-true]).
law(( thread_create((X=inside,event(X)),T),var(X),thread_join(T,true),receive(R),var(X) ), R, [inside]).
law(( worker(fail,A),worker(throw(problem),B),worker(thread_exit(done),C) ),
    A-B-C, [false-exception(problem)-exited(done)]).
law(worker(catch(thread_exit(chosen),_,true),S),S,[exited(chosen)]).
law(( worker((member(V,[first,second]),event(V)),true),receive(X),
      \+thread_get_message(main,second,[timeout(0)]) ), X, [first]).
law(( thread_create(true,T),\+thread_join(T,false),\+is_thread(T) ), x, [x]).
law(( thread_create(fail,T,[alias(failing)]),thread_join(T) ),x,
    raises(thread_error(failing,false))).
law(( thread_create(throw(ball),T,[alias(throwing)]),thread_join(T) ),x,
    raises(thread_error(throwing,exception(ball)))).
law(thread_join(main,_),x,raises(permission_error(join,thread,main))).
law(thread_join(absent,_),x,raises(existence_error(thread,absent))).
law(thread_join(_,_),x,raises(instantiation_error)).
law(thread_create(_,_,[]),x,raises(instantiation_error)).
law(thread_create(true,bound,[]),x,raises(uninstantiation_error(bound))).
law(thread_create(true,_,[alias(main)]),x,raises(permission_error(create,thread,main))).
law(thread_create(true,_,[alias(42)]),x,raises(type_error(atom,42))).
law(thread_create(true,_,[detached(bad)]),x,raises(type_error(bool,bad))).
law(thread_create(true,_,[stack_limit(-1)]),x,raises(domain_error(not_less_than_zero,-1))).
law(thread_create(true,_,[at_exit(42)]),x,raises(type_error(callable,42))).
law(thread_create(true,_,[inherit_from(missing)]),x,raises(existence_error(thread,missing))).
law(( thread_create(thread_get_message(done),T,[alias(busy)]),
      catch(thread_create(true,_,[alias(busy)]),error(F,_),true),
      catch(message_queue_create(busy),error(G,_),true),
      thread_send_message(T,done),thread_join(T) ), F-G,
    [permission_error(create,thread,busy)-permission_error(create,message_queue,busy)]).
law(( thread_create(thread_get_message(done),T,[alias(detached_task),detached(true)]),
      catch(thread_join(T,_),error(F,_),true),thread_send_message(T,done) ),
    F,[permission_error(join,thread,detached_task)]).

% A completed handle still names the result. A join consumes it.
law(( thread_create((thread_self(Me),catch(thread_join(Me,_),error(F,_),true),event(F)),T),
      thread_join(T,true),receive(permission_error(join,thread,H)),H==T ), x, [x]).
law(( worker((thread_create(event(nested),C),thread_join(C),event(parent)),R),
      receive(A),receive(B) ), A-B-R, [nested-parent-true]).

% Delayed work, flags, local clauses and ordinary program state.
law(( assertz(local(parent)),worker((assertz(local(child)),findall(X,local(X),L),event(L)),true),
      receive(Inside),findall(Z,local(Z),Outside) ), Inside-Outside, [[child]-[parent]]).
law(( retractall(shared(_)),worker(assertz(shared(child)),true),findall(X,shared(X),All) ),
    All, [[child]]).
law(( create_prolog_flag(inherited,outer,[]),
      worker(( set_prolog_flag(inherited,own),
               worker((current_prolog_flag(inherited,Seen),event(Seen)),true) ),true),
      receive(Child),current_prolog_flag(inherited,Parent) ), Child-Parent, [own-outer]).
law(( worker(create_prolog_flag(private_value,value,[local(true)]),true),
      \+current_prolog_flag(private_value,_) ), x, [x]).
law(( create_prolog_flag(shared_flag,outer,[shared(true)]),
      worker(set_prolog_flag(shared_flag,inner),true),current_prolog_flag(shared_flag,Now) ),
    Now,[inner]).
law(( retractall(shared(_)),assertz(shared(a)),
      transaction(( assertz(shared(b)),
                    worker((findall(X,shared(X),L),event(L),assertz(shared(c))),true),
                    findall(Z,shared(Z),Inside) )),
      receive(Other),findall(Y,shared(Y),After) ), Other-Inside-After, [[a]-[a,b]-[a,b,c]]).
law(( retractall(shared(_)), \+transaction((assertz(shared(tmp)),worker(assertz(shared(ok)),true),fail)),
      findall(Y,shared(Y),L) ), L, [[ok]]).

% A worker may act on a second mailbox while the first is empty.
law(( thread_create((thread_get_message(item(X)),event(got(X))),A),
      thread_create(thread_send_message(A,item(supplied)),B),
      receive(V),thread_join(A,true),thread_join(B,true) ),V,[got(supplied)]).
law(( thread_create((thread_get_message(go),event(slow)),A),
      thread_create(event(ready),B),receive(First),thread_send_message(A,go),
      receive(Second),thread_join(B,true),thread_join(A,true) ),First-Second,[ready-slow]).
law(( thread_create((event(awake),repeat,fail),T),receive(awake),
      worker(event(other),true),receive(Notice),thread_signal(T,throw(stopped)),thread_join(T,S) ),
    Notice-S,[other-exception(stopped)]).
law(( thread_create((event(ready),thread_get_message(go),event(last)),T),receive(ready),
      thread_signal(T,event(first)),receive(A),thread_send_message(T,go),receive(B),thread_join(T) ),
    A-B,[first-last]).
law(( thread_create((event(ready),thread_get_message(wait)),T),receive(ready),
      thread_signal(T,thread_exit(answer)),thread_join(T,R) ),R,[exited(answer)]).
law(( thread_create((event(ready),thread_get_message(wait)),T),receive(ready),
      thread_signal(T,event(a)),thread_signal(T,event(b)),thread_signal(T,throw(closed)),
      thread_join(T,R),receive(A),receive(B) ),A-B-R,[a-b-exception(closed)]).
law(thread_signal(missing,true),x,raises(existence_error(thread,missing))).
law(thread_signal(main,42),x,raises(domain_error(signal,42))).
law(( sig_atomic((thread_signal(main,event(after)),event(first))),
      receive(A),receive(B) ),A-B,[first-after]).
law(( thread_signal(main,X=local),var(X) ),x,[x]).
law(( engine_create(v,true,E),thread_signal(E,throw(ball)),
      engine_next_reified(E,R),engine_destroy(E) ),R,[throw(ball)]).

% Exit hooks see the exiting identity. Their registrations are local.
on_exit_notice(Id) :- event(finished(Id)).
law(( thread_create((thread_at_exit(event(second)),thread_at_exit(event(first))),T,
                   [at_exit(event(last))]),thread_join(T),receive(A),receive(B),receive(C) ),
    A-B-C,[first-second-last]).
law(( thread_create((prolog_listen(this_thread_exit,event(gone)),fail),T),
      thread_join(T,false),receive(gone),worker(true,true),
      \+thread_get_message(main,gone,[timeout(0)]) ),x,[x]).
law(( setup_call_cleanup(prolog_listen(thread_exit,on_exit_notice),
                         (thread_create(true,T),thread_join(T,true),receive(finished(A)),T==A),
                         prolog_unlisten(thread_exit,on_exit_notice)),
      worker(true,true),\+thread_get_message(main,finished(_),[timeout(0)]) ),x,[x]).

% Signal masking protects a finalizer. Its siblings can still make progress.
law(( thread_create((thread_get_message(go),event(finished)),T),
      setup_call_cleanup(true,true,(thread_send_message(T,go),thread_join(T,R))),
      receive(finished) ), R,[true]).
law(( thread_create((thread_get_message(go),event(on_error)),T),
      catch(setup_call_cleanup(true,throw(problem),
                               (thread_send_message(T,go),thread_join(T))),problem,true),
      receive(on_error),\+is_thread(T) ), x,[x]).
law(( thread_create((thread_at_exit(thread_get_message(go)),event(ending)),T),
      receive(ending),thread_send_message(T,go),thread_join(T,R) ), R,[true]).
law(( thread_create(setup_call_cleanup(true,true,
                         (event(in_cleanup),thread_get_message(go))),T),
      receive(in_cleanup),thread_send_message(T,go),thread_join(T,R) ), R,[true]).
law(( engine_create(R,(thread_create(true,T),thread_join(T,R)),E),
      engine_next(E,Status),engine_destroy(E) ), Status,[true]).

% A request owns its reply even when the engine has fetched the input
% and must wait for another execution before it can yield.
serve_count(N) :-
    engine_fetch(X),
    ( X == read -> engine_yield(N)
    ; M is N+1, engine_yield(X), serve_count(M) ).
law(( engine_create(_,serve_count(0),E),
      findall(T,(between(1,4,I),
                 thread_create(forall(between(1,10000,J),engine_post(E,I-J,I-J)),T,[])),Ts),
      findall(S,(member(T,Ts),thread_join(T,S)),Ss),
      engine_post(E,read,N),engine_destroy(E) ), Ss-N, [[true,true,true,true]-40000]).

wait_to_answer(Q) :-
    engine_fetch(X), event(fetched), thread_get_message(Q,release),
    engine_yield(X), serve_count(1).
second(post,E) :- engine_post(E,b,b).
second(separate,E) :- engine_post(E,b), engine_next(E,b).
second(destroy,E) :- engine_destroy(E).
law(( member(How,[post,separate,destroy]), message_queue_create(Q),
      engine_create(_,wait_to_answer(Q),E),
      thread_create(engine_post(E,a,a),A),receive(fetched),
      thread_property(E,status(Running)),thread_property(E,thread(Owner)),Owner==A,
      thread_create((event(trying),second(How,E)),B),
      receive(trying),garbage_collect,thread_send_message(Q,release),
      thread_join(A,SA),thread_join(B,SB),
      (How == destroy -> \+ is_engine(E) ; engine_destroy(E)), message_queue_destroy(Q) ),
    How-Running-SA-SB,[post-running-true-true,separate-running-true-true,destroy-running-true-true]).
law(( message_queue_create(Q), engine_create(_,wait_to_answer(Q),E),
      thread_create((engine_post(E,a,a),thread_get_message(finish)),T), receive(fetched),
      thread_signal(T,throw(stopped)), thread_send_message(Q,release),
      thread_join(T,S), engine_post(E,b,R), engine_post(E,read,N),
      engine_destroy(E),message_queue_destroy(Q) ), S-R-N,[exception(stopped)-b-2]).
% A signal addressed to the engine must wake its caller, even when
% the engine is waiting on a different resource.
law(( message_queue_create(Q), engine_create(_,wait_to_answer(Q),E),
      thread_create(catch(engine_post(E,a,_),X,event(caught(X))),T), receive(fetched),
      thread_signal(E,throw(closed)),
      (receive(caught(Ball)) -> true ; thread_send_message(Q,release),Ball=missed),
      thread_join(T,S),engine_destroy(E),message_queue_destroy(Q) ), Ball-S,[closed-true]).

% Locks are recursive and belong to the execution. A generation may
% become unavailable during a wait. Destruction while held is deferred.
law(( mutex_create(M),blob(M,mutex),findall(P,mutex_property(M,P),L),mutex_destroy(M) ),
    L,[[status(unlocked)]]).
law(( mutex_create(M,[alias(shared_gate)]),findall(P,mutex_property(M,P),L),
      mutex_destroy(M) ),M-L,[shared_gate-[alias(shared_gate),status(unlocked)]]).
law(( mutex_create(duplicate_gate),
      setup_call_cleanup(true,mutex_create(duplicate_gate),mutex_destroy(duplicate_gate)) ),
    x,raises(permission_error(create,mutex,duplicate_gate))).
law(mutex_create(a,[alias(b)]),x,raises(uninstantiation_error(a))).
law(mutex_create(1),x,raises(type_error(mutex,1))).
law(mutex_create(_,[alias(1)]),x,raises(type_error(atom,1))).
lock_counts(L,C) :-
    with_output_to(string(T),mutex_statistics),
    split_string(T,"\n","",Lines), member(Line,Lines),
    split_string(Line," "," ",["L_UMUTEX",Held,Waits]),
    number_string(L,Held), number_string(C,Waits).
law((lock_counts(A,B),mutex_create(M),mutex_lock(M),mutex_lock(M),mutex_unlock(M),
     mutex_unlock(M),with_mutex(M,true),mutex_destroy(M),
     lock_counts(X,Y),X>=A+3,Y>=B,Y=<X),ok,[ok]).
law(mutex_lock(_),x,raises(instantiation_error)).
law(mutex_lock(f(a)),x,raises(type_error(mutex,f(a)))).
law(mutex_trylock(4),x,raises(type_error(mutex,4))).
law(mutex_destroy(no_gate),x,raises(existence_error(mutex,no_gate))).
law(mutex_unlock(no_gate),x,raises(existence_error(mutex,no_gate))).
law(mutex_property(no_gate,_),x,raises(existence_error(mutex,no_gate))).
law(( mutex_create(gate),
      setup_call_cleanup(true,mutex_unlock(gate),mutex_destroy(gate)) ),
    x,raises(permission_error(unlock,mutex,gate))).
% The mutex commits a successful goal with its bindings. When a later
% goal throws, cleanup instead observes the restored outer variables.
cleanup_view(Why,T,U) :-
    functor(Why,F,_),
    (cyclic_term(T) -> Kind=loop ; Kind=plain),
    (T==U -> Eq=same ; Eq=apart),
    nb_setval('$mutex_cleanup',F-Kind-Eq).
mutex_exit(How,Result) :-
    nb_setval('$mutex_cleanup',none),
    catch(with_mutex(probe_lock,
            ( setup_call_catcher_cleanup(true,(X=Y;fail),Why,cleanup_view(Why,X,Y)),
              X=loop(Y), (How==abrupt -> throw(ball) ; true) )),ball,true),
    nb_getval('$mutex_cleanup',Result),nb_delete('$mutex_cleanup').
law(mutex_exit(normal,R),R,[(!)-loop-same]).
law(mutex_exit(abrupt,R),R,[external_exception-plain-apart]).

law(( mutex_lock(nested),with_mutex(nested,(garbage_collect,
           mutex_property(nested,status(locked(main,N))))),
      mutex_property(nested,status(locked(main,M))),mutex_unlock(nested),
      mutex_property(nested,status(unlocked)),mutex_destroy(nested) ), N-M,[2-1]).
law(( mutex_create(M),mutex_trylock(M),mutex_lock(M),mutex_property(M,status(locked(main,2))),
      mutex_destroy(M),mutex_unlock(M),mutex_property(M,status(locked(main,1))),mutex_unlock(M),
      catch(mutex_property(M,_),error(existence_error(mutex,H),_),true),H==M ),x,[x]).
law(( mutex_create(M),with_mutex(M,mutex_destroy(M)),
      catch(with_mutex(M,true),error(existence_error(mutex,H),_),true),H==M ),x,[x]).
law(( mutex_create(M),mutex_destroy(M),
      catch(transaction(event(too_early),true,M),error(existence_error(mutex,H),_),true),
      H==M,\+thread_get_message(main,too_early,[timeout(0)]) ),x,[x]).
law(( mutex_create(M),transaction(garbage_collect,
           (garbage_collect,mutex_property(M,status(locked(main,1)))),M),
      mutex_property(M,status(unlocked)),mutex_destroy(M) ),x,[x]).
law(( worker((mutex_lock(lock_a),mutex_lock(lock_b),mutex_lock(lock_a),throw(problem)),
             exception(problem)),
      mutex_property(lock_a,status(unlocked)),mutex_property(lock_b,status(unlocked)),
      mutex_destroy(lock_a),mutex_destroy(lock_b) ),x,[x]).
law(( mutex_create(M),thread_create(with_mutex(M,(event(held),thread_get_message(go))),T),
      receive(held),mutex_property(M,status(locked(Owner,1))),Owner==T,
      \+mutex_trylock(M),catch(mutex_unlock(M),error(permission_error(unlock,mutex,H),_),true),
      H==M,thread_send_message(T,go),thread_join(T),
      mutex_property(M,status(unlocked)),mutex_destroy(M) ),x,[x]).
law(( mutex_create(M),mutex_lock(M),thread_create((event(taking),mutex_lock(M),
           event(inside),mutex_unlock(M)),T),receive(taking),\+thread_peek_message(inside),
      mutex_unlock(M),receive(inside),thread_join(T),mutex_destroy(M) ),x,[x]).
law(( mutex_create(M),mutex_lock(M),thread_create((event(waiting),with_mutex(M,fail)),T),
      receive(waiting),thread_signal(T,throw(end)),thread_join(T,exception(end)),
      mutex_property(M,status(locked(main,1))),mutex_unlock(M),mutex_destroy(M) ),x,[x]).
law(( mutex_create(M),engine_create(X,with_mutex(M,mutex_property(M,status(locked(X,1)))),E),
      engine_next(E,Owner),Owner==E,engine_destroy(E),mutex_destroy(M) ),x,[x]).

% Selecting a different stream changes the current execution only.
law(( setup_call_cleanup(open_null_stream(N),
                         (current_output(P),worker(set_output(N),true),current_output(P)),
                         close(N)) ),x,[x]).
law(( setup_call_cleanup(open_string("ab",S),
                         (current_input(P),worker(set_input(S),true),current_input(P)),
                         close(S)) ),x,[x]).
law(( with_output_to(string(Outer),
        ( current_output(Stream),
          thread_create((current_output(Inside),event(port(Inside)),
                         with_output_to(string(Value),(write(a),event(capturing),
                             thread_get_message(go),write(b))),event(text(Value))),T),
          receive(port(Saved)),Stream==Saved,receive(capturing),write(parent),
          thread_send_message(T,go),thread_join(T),receive(text(Inner)) )) ),
    Outer-Inner, ["parent"-"ab"]).

% The kernel must be able to schedule the parent while a child waits
% for a separate process. The process handle still denotes one launch.
law(( setup_call_cleanup(process_create(path(sleep),['1'],[process(P)]),
            (thread_create((event(entered),process_wait(P,S),event(outcome(S))),T),
             receive(entered),process_wait(P,timeout,[timeout(0)]),process_kill(P),
             receive(outcome(Result)),thread_join(T)),
            (catch(process_kill(P),_,true),catch(process_wait(P,_),_,true))) ),
    Result,[killed(15)]).

% Nobody asks a detached thread how it ended. It tells that itself, unless it succeeded.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
user:message_hook(abnormal_thread_completion(Goal,How),Kind,_) :- event(died(Kind,Goal,How)).
detached(G) :- thread_create(G,_,[detached(true),at_exit(event(end))]), receive(end).
died(G,M) :- detached(G), receive(died(Kind,Goal,How)), M = [Kind,Goal,How].
law(died(fail,M),M,[[warning,fail,fail]]).
law(died(throw(oops),M),M,[[warning,throw(oops),exception(oops)]]).
law(died(elsewhere:throw(oops),M),M,[[warning,elsewhere:throw(oops),exception(oops)]]).
law((detached(true),detached(member(_,[1,2])),\+thread_peek_message(main,died(_,_,_))),x,[x]).
law((worker(fail,A),worker(throw(oops),B),\+thread_peek_message(main,died(_,_,_))),A-B,[false-exception(oops)]).

% Its messages have its name.
message_of(Thread,Text) :-
    tmp_file_stream(text,File,S), close(S),
    thread_create((open(File,write,Out),set_stream(Out,alias(user_error)),
                   print_message(warning,format("m",[])),close(Out)),T,[alias(Thread)]),
    thread_join(T), setup_call_cleanup(open(File,read,In),read_string(In,_,Text),close(In)), delete_file(File).
law(message_of(named_thread,X),X,["Warning: [Thread named_thread] m\n"]).
law((current_prolog_flag(message_context,Old),
     setup_call_cleanup(set_prolog_flag(message_context,[]),message_of(named_thread,X),
                        set_prolog_flag(message_context,Old))),X,["Warning: m\n"]).

:- initialization((check_laws(threads),halt),main).
