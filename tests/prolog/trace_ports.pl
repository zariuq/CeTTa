% Compare observable debugger events. A position inside the body has
% its own numbering on each machine. Zero means another clause.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic seen/2, reply/3, retried/0, relocate/0.
:- multifile user:prolog_trace_interception/4.
:- discontiguous law/3.

watched(Name) :-
    memberchk(Name,[top,mid,leaf,tail_goal,choose,first,miss,inner,outer,throw,
                    handler,wrong,protect,cleanup,again,earlier,late,bad,open_ball,joined,app]).

kind(redo(0),clause) :- !.
kind(redo(N),branch) :- integer(N), !.
kind(cut_call(N),cut_call) :- integer(N), !.
kind(cut_exit(N),cut_exit) :- integer(N), !.
kind(exception(error(E,_)),error(F)) :- functor(E,F,_), !.
kind(Port,Port).

user:prolog_trace_interception(Port,F,Choice,Action) :-
    ( prolog_frame_attribute(F,goal,Qualified),strip_module(Qualified,_,Goal),
      functor(Goal,Name,_),watched(Name) ->
        kind(Port,K), assertz(seen(K,Name)),
        ( relocate -> garbage_collect, prolog_frame_attribute(F,goal,_),
                      prolog_choice_attribute(Choice,type,_) ; true ),
        ( retract(reply(Name,K,How)) -> respond(How,F,Action) ; Action=continue )
    ; Action=continue ).

respond(parent,F,skip(P)) :- !, prolog_frame_attribute(F,parent,P).
respond(restart,F,retry(P)) :- !, prolog_frame_attribute(F,parent,P).
respond(mark,_,retry) :- !, assertz(retried).
respond(A,_,A).

top(X) :- mid(X), tail_goal(X).
mid(X) :- leaf(X).
leaf(1).
leaf(2).
tail_goal(_).
first(X) :- mid(X), !.
choose(X) :- (X=1;X=2).
miss(X) :- mid(X), fail.
inner :- throw(ball).
outer :- inner.
handler :- catch(outer,ball,true).
wrong :- catch(outer,other,fail).
protect :- setup_call_cleanup(true,outer,cleanup).
cleanup :- assertz(seen(done,cleanup)).
again :- (retried -> true ; throw(ball)).
earlier(a).
earlier(b).
late :- earlier(_), inner.
bad :- X is 1/0, X=1.
open_ball :- throw(ball(_,_)).
app([],L,L).
app([X|Xs],L,[X|Ys]) :- app(Xs,L,Ys).
joined(L) :- app([1,2],[z],L).

run(Goal,Setup,Answers,Hits) :-
    '$visible'(V,V),'$leash'(L,L),
    retractall(seen(_,_)),retractall(retried),retractall(reply(_,_,_)),
    setup_call_cleanup(true,
        (once(Setup),trace,catch(findall(Goal,Goal,Answers),Ball,Answers=threw(Ball))),
        (notrace,nodebug,'$visible'(_,V),'$leash'(_,L),retractall(relocate))),
    findall(P-N,retract(seen(P,N)),Hits).

law(run(mid(_),true,L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,call-leaf,exit-leaf,exit-mid,clause-leaf,exit-leaf,exit-mid]]).
law(run(mid(_),visible(-all),L,H),L-H,[[mid(1),mid(2)]-[]]).
law(run(mid(_),visible([-all,+exit]),L,H),L-H,
    [[mid(1),mid(2)]-[exit-leaf,exit-mid,exit-leaf,exit-mid]]).
law(run(mid(_),visible(-exit),L,H),L-H,[[mid(1),mid(2)]-[call-mid,call-leaf,clause-leaf]]).
law(run(mid(_),leash(-all),L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,call-leaf,exit-leaf,exit-mid,clause-leaf,exit-leaf,exit-mid]]).
law(run(choose(_),true,L,H),L-H,[[choose(1),choose(2)]-[call-choose,exit-choose,branch-choose,exit-choose]]).
law(run(miss(_),visible([-all,+fail]),L,H),L-H,[[]-[fail-miss]]).
law(run(first(_),(visible(+unify),visible(+cut),assertz(relocate)),L,H),L-H,
    [[first(1)]-[call-first,unify-first,call-mid,unify-mid,call-leaf,unify-leaf,exit-leaf,
                 exit-mid,cut_call-first,cut_exit-first,exit-first]]).
law(run(leaf(_),visible(+unify),L,H),L-H,
    [[leaf(1),leaf(2)]-[call-leaf,unify-leaf,exit-leaf,clause-leaf,unify-leaf,exit-leaf]]).
law(run(mid(_),assertz(reply(leaf,call,up)),L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,call-leaf,exit-mid,clause-leaf,exit-leaf,exit-mid]]).
law(run(mid(_),assertz(reply(leaf,call,parent)),L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,call-leaf,exit-mid,clause-leaf,exit-leaf,exit-mid]]).
law(run(mid(_),assertz(reply(mid,call,skip)),L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,exit-mid,clause-leaf,exit-leaf,exit-mid]]).
law(run(mid(_),(assertz(relocate),assertz(reply(leaf,exit,restart))),L,H),L-H,
    [[mid(1),mid(2)]-[call-mid,call-leaf,exit-leaf,call-mid,call-leaf,exit-leaf,exit-mid,
                      clause-leaf,exit-leaf,exit-mid]]).
law(run(mid(_),assertz(reply(leaf,call,fail)),L,H),L-H,[[]-[call-mid,call-leaf,fail-mid]]).
law(run(mid(_),assertz(reply(leaf,exit,fail)),L,H),L-H,[[]-[call-mid,call-leaf,exit-leaf,fail-mid]]).
law(run(top(_),assertz(reply(mid,call,leap)),L,H),L-H,[[top(1),top(2)]-[call-top,call-mid]]).
law(run(top(_),assertz(reply(mid,call,nodebug)),L,H),L-H,[[top(1),top(2)]-[call-top,call-mid]]).

law(run(outer,assertz(relocate),L,H),L-H,
    [threw(ball)-[call-outer,call-inner,call-throw,exception(ball)-throw,exception(ball)-inner,
                  exception(ball)-outer]]).
law(run(outer,visible(-exception),L,H),L-H,[threw(ball)-[call-outer,call-inner,call-throw]]).
law(run(handler,true,L,H),L-H,
    [[handler]-[call-handler,call-outer,call-inner,call-throw,exception(ball)-throw,
                exception(ball)-inner,exception(ball)-outer,exit-handler]]).
law(run(wrong,true,L,H),L-H,
    [threw(ball)-[call-wrong,call-outer,call-inner,call-throw,exception(ball)-throw,
                  exception(ball)-inner,exception(ball)-outer,exception(ball)-wrong]]).
law(run(protect,assertz(relocate),L,H),L-H,
    [threw(ball)-[call-protect,call-outer,call-inner,call-throw,exception(ball)-throw,
                  exception(ball)-inner,exception(ball)-outer,call-cleanup,done-cleanup,
                  exit-cleanup,exception(ball)-protect]]).
law(run(late,true,L,H),L-H,
    [threw(ball)-[call-late,call-earlier,exit-earlier,call-inner,call-throw,exception(ball)-throw,
                  exception(ball)-inner,exception(ball)-late]]).
law(run(again,assertz(reply(again,exception(ball),mark)),L,H),L-H,
    [[again]-[call-again,branch-again,call-throw,exception(ball)-throw,exception(ball)-again,
              call-again,exit-again]]).
law(run(bad,assertz(relocate),threw(error(evaluation_error(zero_divisor),_)),H),H,
    [[call-bad,error(evaluation_error)-bad]]).

% Each recursive call has its ports, and the output survives a collection at any of them.
law(run(joined(_),visible([-all,+call]),[joined(X)],H),X-H,
    [[1,2,z]-[call-joined,call-app,call-app,call-app]]).
law(run(joined(_),(visible([-all,+unify,+exit]),assertz(relocate)),[joined(X)],H),X-H,
    [[1,2,z]-[unify-joined,unify-app,unify-app,unify-app,exit-app,exit-app,exit-app,exit-joined]]).
% A ball keeps its variables when a hook collects at the ports that it passes.
law((run(catch(open_ball,B,true),assertz(relocate),[catch(_,ball(X,Y),_)],H),X\==Y,var(B)),H,
    [[call-open_ball,call-throw,exception(ball(_,_))-throw,exception(ball(_,_))-open_ball]]).

:- initialization((check_laws(trace_ports),halt),main).
