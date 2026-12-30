/* Interactive operations on the ordinary thread directory. A stopped
 * thread waits on a private queue until the requesting scope closes it. */
:- module(thread_util,[threads/0,join_threads/0,thread_alias/1,
                      with_stopped_threads/2,thread_has_console/0,
                      attach_console/0,attach_console/1,tspy/1,tspy/2,
                      tdebug/0,tdebug/1,tnodebug/0,tnodebug/1,
                      tbacktrace/1,tbacktrace/2,tprofile/1]).
:- meta_predicate with_stopped_threads(0,+), tspy(:), tspy(:,+).
:- autoload(library(lists),[member/2]).
:- autoload(library(assoc),[empty_assoc/1,get_assoc/5,put_assoc/4,gen_assoc/3]).
:- autoload(library(option),[option/3,select_option/4]).
:- autoload(library(error),[must_be/2]).
:- autoload(library(thread),[call_in_thread/2,call_in_thread/3]).
:- autoload(library(statistics),[thread_statistics/2]).
:- autoload(library(prolog_stack),[get_prolog_backtrace/3,print_prolog_backtrace/3,
                                    prolog_stack_frame_property/2]).
:- multifile prolog:open_console/4.
:- thread_local attached/3.

thread_alias(Alias) :- thread_self(Self),set_thread(Self,alias(Alias)).

threads :-
    format(user_error,'% Thread~t~22|Class~t~36|Status~t~50|Debug~t~60|Time~t~71|Stack use~n',[]),
    forall((thread_statistics(T,Info),get_dict(time,Info,Time)),
           ( get_dict(cpu,Time,Seconds),get_dict(id,Info,Id),get_dict(status,Info,Status),
             get_dict(stacks,Info,Stacks),get_dict(total,Stacks,Total),get_dict(usage,Total,Used),
             thread_property(T,class(Class)),thread_property(T,debug(Debug)),
             format(user_error,'% ~w~t~22|~w~t~36|~w~t~50|~w~t~60|~3f~t~71|~D~n',
                    [Id,Class,Status,Debug,Seconds,Used]) )).

join_threads :-
    forall((thread_property(T,status(S)),S\==running,S\==suspended,
            thread_property(T,detached(false))),
           catch(thread_join(T,_),error(existence_error(thread,_),_),true)).

with_stopped_threads(Goal,Options) :-
    option(stop_nodebug_threads(All),Options,false),option(except(Except),Options,[]),
    must_be(list,Except),thread_self(Self),
    setup_call_cleanup(message_queue_create(Gate),
        ( forall(stoppable(Self,Except,All,T),
                 catch(thread_signal(T,thread_util:park(Gate)),
                       error(existence_error(thread,_),_),true)),
          once(Goal) ),
        message_queue_destroy(Gate)).

stoppable(Self,Except,All,T) :-
    thread_property(T,status(running)),T\==Self,thread_property(T,engine(false)),
    ( All==true -> true ; thread_property(T,debug(true)) ),
    thread_property(T,id(Id)),
    \+ ( member(Omit,Except), ( Omit==T ; Omit==Id ;
         nonvar(Omit),catch(thread_property(Omit,id(Id)),_,fail) ) ).

% Closing the queue releases all waiters. A late interrupt that first
% reaches its target after the close returns immediately.
park(Gate) :-
    catch(thread_get_message(Gate,_),error(existence_error(message_queue,_),_),true).

thread_has_console :- thread_self(main),!.
thread_has_console :- attached(I,O,E),is_stream(I),is_stream(O),is_stream(E).
attach_console :- attach_console(_).
attach_console(Title) :-
    ( thread_has_console -> true
    ; thread_self(Self),
      ( var(Title) -> format(atom(Title),'Prolog thread ~w',[Self]) ; true ),
      ( prolog:open_console(Title,I,O,E)
      -> set_prolog_IO(I,O,E),asserta(attached(I,O,E)),
         thread_at_exit(thread_util:close_console(I,O,E))
      ; throw(error(resource_error(console),context(thread_util:attach_console/1,Title))) ) ).
close_console(I,O,E) :-
    sort([I,O,E],Streams),forall(member(S,Streams),(is_stream(S)->close(S);true)).

tdebug :- debug_all(true).
tdebug(T) :- set_thread(T,debug_mode(true)).
tnodebug :- debug_all(false).
tnodebug(T) :- set_thread(T,debug_mode(false)).
debug_all(Enabled) :-
    forall((thread_property(T,status(running)),thread_property(T,debug(true))),
           catch(set_thread(T,debug_mode(Enabled)),error(existence_error(thread,_),_),true)).

tspy(Spec) :- install(Spec,all), tdebug.
tspy(Spec,T) :- thread_property(T,id(Id)),install(Spec,Id),tdebug(T).

install(Spec,Scope) :-
    use_module(library(prolog_breakpoints),[]),
    prolog_debug_tools:predicates(Spec,Heads),
    forall(member(Head,Heads),'$spy_point'(Head,Scope)).

tbacktrace(T) :- tbacktrace(T,[]).
tbacktrace(T,Options) :-
    ( current_prolog_flag(backtrace_depth,D) -> true ; D=20 ),
    select_option(depth(Depth),Options,Rest,D),
    call_in_thread(T,thread_util:trace_of(Depth,Rest,Trace)),
    print_prolog_backtrace(user_error,Trace,Rest).
trace_of(Depth,Options,Trace) :- get_prolog_backtrace(Depth,Trace,Options).

% Sample the interrupted stack and count each predicate once per
% sample, so a recursive path cannot exceed the number of samples.
tprofile(T) :-
    thread_statistics(T,cputime,Start),thread_statistics(T,inferences,N0),
    format(user_error,'Sampling ~w. Press a key to finish.~n',[T]),
    empty_assoc(Empty),samples(T,Empty,Rows,0,Count),
    ( catch(thread_statistics(T,cputime,Stop),_,fail),
      catch(thread_statistics(T,inferences,N1),_,fail)
    -> Seconds is Stop-Start,Inferences is N1-N0,
       format(user_error,'~D inferences in ~3f CPU seconds~n',[Inferences,Seconds])
    ; true ),
    format(user_error,'~d stack samples~n',[Count]),
    forall(gen_assoc(Name,Rows,N),format(user_error,'~D  ~q~n',[N,Name])).

samples(T,In,Rows,N,Count) :-
    wait_for_input([user_input],Ready,0.02),
    ( Ready\==[] -> get_single_char(_),Rows=In,Count=N
    ; catch(call_in_thread(T,thread_util:sample(PIs),[timeout(1)]),
            error(existence_error(thread,_),_),fail)
    -> record_hits(PIs,In,Next),N1 is N+1,samples(T,Next,Rows,N1,Count)
    ; Rows=In,Count=N ).
record_hits([],Rows,Rows).
record_hits([PI|Rest],In,Out) :-
    ( get_assoc(PI,In,N,Next,N1) -> N1 is N+1 ; put_assoc(PI,In,1,Next) ),
    record_hits(Rest,Next,Out).
sample(PIs) :-
    get_prolog_backtrace(100,Frames,[]),
    findall(PI,(member(Frame,Frames),prolog_stack_frame_property(Frame,predicate(PI)),
                PI\=thread_util:_,PI\=thread:_,PI\=prolog_stack:_),Found),
    sort(Found,PIs).
