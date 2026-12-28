% Exercise the native debugger without a display or an interactive terminal.
:- use_module(laws).
:- use_module(library(threadutil)).
:- use_module(library(prolog_breakpoints)).
:- use_module(library(lists)).
:- dynamic row/1, stopped/1, reply/1.
:- multifile user:prolog_trace_interception/4, prolog:open_console/4.
:- discontiguous law/3.

row(a). row(b).
other(t).
double(X) :- row(X),row(X).
prolog_trace_interception(Port,Frame,Choice,Action) :-
    garbage_collect,
    prolog_frame_attribute(Frame,predicate_indicator,PI),
    prolog_frame_attribute(Frame,argument(1),X),
    prolog_frame_attribute(Frame,goal,Goal),arg(1,Goal,Y),X==Y,
    prolog_frame_attribute(Frame,parent,Parent),
    prolog_frame_attribute(Parent,level,N),N>=0,
    prolog_choice_attribute(Choice,type,_),
    thread_self(T),assertz(stopped(T-Port-PI-X)),
    ( retract(reply(R)) -> Action=R ; Action=leap ).

observe(Go,Events) :-
    setup_call_cleanup(retractall(stopped(_)),once(Go),
                       (tnodebug,nospyall,retractall(reply(_)))),
    findall(E,stopped(E),Events).

% A call has a single entry even with two answers, and one when none match.
law(observe((tspy(row/1),tspy(row/1),findall(X,row(X),[a,b]),\+row(missing),
             assertz(row(c)),row(c),retractall(row(c)),nospy(row/1),row(a)),Rs),
    Rs,[[main-call-row/1-_,main-call-row/1-missing,main-call-row/1-c]]).
law(observe((spy([row/1,other/1]),other(t),row(a),nospyall,row(b)),Rs),
    Rs,[[main-call-other/1-t,main-call-row/1-a]]).
law(observe((spy(double/1),double(a),tnodebug,double(b)),Rs),
    Rs,[[main-call-double/1-a]]).
law(observe((spy(row),assertz(reply(fail)),\+row(a),assertz(reply(ignore)),
             row(missing),assertz(reply(retry)),row(b)),Rs),
    Rs,[[main-call-row/1-a,main-call-row/1-missing,main-exit-row/1-missing,
         main-call-row/1-b,main-call-row/1-b]]).
law(observe((spy(row/1),assertz(reply(skip)),row(a)),Rs),
    Rs,[[main-call-row/1-a,main-exit-row/1-a]]).
law(observe((spy(row/1),assertz(reply(continue)),\+row(none)),Rs),
    Rs,[[main-call-row/1-none,main-fail-row/1-none]]).
law(observe((spy(row/1),assertz(reply(nodebug)),row(a),row(b)),Rs),
    Rs,[[main-call-row/1-a]]).
law(observe((spy(row/1),tdebug,findall(X,call(row(X)),[a,b])),Rs),
    Rs,[[main-call-row/1-_]]).
law(tspy(no_such/2),x,raises(existence_error(procedure,no_such/2))).

run :-
    thread_send_message(main,ready),thread_get_message(go),
    row(a),double(b),thread_send_message(main,done).
worker :-
    thread_create(run,T,[alias(subject)]),thread_get_message(main,ready,[timeout(3)]),
    tspy([row/1,double/1],T),tdebug(main),row(b),double(a),
    thread_send_message(T,go),thread_get_message(main,done,[timeout(3)]),thread_join(T,true),
    thread_create(row(b),U,[alias(subject)]),thread_join(U,true).
law(observe(worker,Rs),Rs,[[subject-call-row/1-a,subject-call-double/1-b,
                            subject-call-row/1-b,subject-call-row/1-b]]).

prolog:open_console(test,I,O,E) :-
    open_string("abc",I),open_null_stream(O),open_null_stream(E).
console :-
    \+thread_has_console,attach_console(test),thread_has_console,
    attach_console(again),get_char(a),write(yes).
law((thread_has_console,thread_create(console,T,[]),thread_join(T,R)),R,[true]).
law((thread_create(attach_console(missing),T,[]),thread_join(T,R)),R,
    [exception(error(resource_error(console),context(thread_util:attach_console/1,missing)))]).

:- initialization((check_laws(thread_inspection),halt)).
