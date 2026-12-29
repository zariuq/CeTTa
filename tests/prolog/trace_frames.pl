% An observer may collect memory before looking up the selected clause.
% The current call can have a retry even when its caller has none.
:- use_module(laws).
:- use_module(library(lists)).
:- multifile user:prolog_trace_interception/4.
:- dynamic event/1, request/2.
:- discontiguous law/3.

user:prolog_trace_interception(Port,F,_,Act) :-
    ( prolog_frame_attribute(F,goal,Qualified), strip_module(Qualified,_,Goal),
      functor(Goal,Name,_), memberchk(Name,[parent,child,top,leaf,choice,ordered]) ->
        garbage_collect,garbage_collect_clauses,
        prolog_frame_attribute(F,skipped,Skipped),
        prolog_frame_attribute(F,has_alternatives,More),
        ( prolog_frame_attribute(F,clause,R) ->
            clause_property(R,predicate(_:Name/_)), Known=yes
        ; Known=no ),
        functor(Port,K,_),
        ( prolog_frame_attribute(F,parent,P),prolog_frame_attribute(P,goal,Q),
          strip_module(Q,_,A),functor(A,N,_),memberchk(N,[parent,top,ordered]) ->
            From=N ; From=root ),
        assertz(event(at(K,Name,From,Known,More,Skipped))),
        ( K==call,request(Name,Action) -> Act=Action ; Act=continue )
    ; Act=continue ).

top(X) :- leaf(X).
leaf(a).
leaf(b).
choice(D) :- deterministic(D),nonvar(D).
ordered(X,D) :- leaf(X),deterministic(D),nonvar(D).
parent(X) :-
    prolog_current_frame(F),prolog_frame_attribute(F,skipped,B),
    assertz(event(during(parent,B))),child(X).
child(X) :-
    prolog_current_frame(F),prolog_frame_attribute(F,skipped,X),
    assertz(event(during(child,X))).

run(G,Setup,Answers,Events) :-
    '$visible'(V,V),retractall(event(_)),retractall(request(_,_)),
    setup_call_cleanup(true,(once(Setup),trace,findall(G,G,Answers)),
                       (notrace,nodebug,'$visible'(_,V))),
    findall(E,retract(event(E)),Events).

law(run(leaf(_),true,L,H),L-H,[[leaf(a),leaf(b)]-[
    at(call,leaf,root,no,false,false),at(exit,leaf,root,yes,true,false),
    at(redo,leaf,root,yes,false,false),at(exit,leaf,root,yes,false,false)]]).
law(run(top(_),visible(+unify),L,H),L-H,[[top(a),top(b)]-[
    at(call,top,root,no,false,false),at(unify,top,root,yes,false,false),
    at(call,leaf,top,no,false,false),at(unify,leaf,top,yes,true,false),
    at(exit,leaf,top,yes,true,false),at(exit,top,root,yes,false,false),
    at(redo,leaf,top,yes,false,false),at(unify,leaf,top,yes,false,false),
    at(exit,leaf,top,yes,false,false),at(exit,top,root,yes,false,false)]]).
law(run(parent(_),assertz(request(parent,skip)),L,H),L-H,[[parent(false)]-[
    at(call,parent,root,no,false,false),during(parent,true),during(child,false),
    at(exit,parent,root,yes,false,true)]]).
law(run(parent(_),assertz(request(child,skip)),L,H),L-H,[[parent(true)]-[
    at(call,parent,root,no,false,false),during(parent,false),at(call,child,parent,no,false,false),
    during(child,true),at(exit,child,parent,yes,false,true),at(exit,parent,root,yes,false,false)]]).
law(run(parent(_),assertz(request(child,up)),L,H),L-H,[[parent(false)]-[
    at(call,parent,root,no,false,false),during(parent,false),at(call,child,parent,no,false,false),
    during(child,false),at(exit,parent,root,yes,false,true)]]).
law(run(choice(_),true,L,_),L,[[choice(true)]]).
law(run(ordered(_,_),true,L,_),L,[[ordered(a,false),ordered(b,true)]]).
law(run(top(_),(debug,prolog_skip_level(_,0)),L,H),L-H,[[top(a),top(b)]-[]]).

:- initialization((check_laws(trace_frames),halt),main).
