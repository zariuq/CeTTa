% A blocked post remains in the queue. Inspecting its goal never
% binds the original variable or the pattern used for inspection.
:- use_module(laws).
:- use_module(library(dif)).
:- discontiguous law/3.
:- dynamic got/1.

recorded_signal(X) :- assertz(got(X)).
elsewhere:recorded_signal(X) :- assertz(user:got(other(X))).
send(X) :- thread_self(Me),thread_signal(Me,recorded_signal(X)).
collect(L) :- findall(X,retract(got(X)),L).

law(sig_pending(P),P,[[]]).
law(sig_pending(foo),x,[]).
law(sig_remove(_,P),P,[[]]).
law(sig_atomic((send(a),send(b),send(a),sig_pending(L),sig_remove(recorded_signal(X),M),
                var(X),sig_pending([]))),L-M,
    [[recorded_signal(a),recorded_signal(b),recorded_signal(a)]-
     [recorded_signal(a),recorded_signal(b),recorded_signal(a)]]).
law((sig_atomic((send(V),send(a),sig_remove(recorded_signal(c),M),sig_pending(R))),var(V),collect(L)),
    M-R-L,[[recorded_signal(_)]-[recorded_signal(a)]-[a]]).
law(sig_atomic((send(V),sig_pending([recorded_signal(X)]),X=y,var(V),
                sig_remove(_, [recorded_signal(Y)]),var(Y))),yes,[yes]).
law((sig_atomic((send(a),\+sig_remove(recorded_signal(a),[]),sig_pending(P))),collect(L)),
    P-L,[[recorded_signal(a)]-[a]]).
law((sig_atomic((send(1),send(2),\+sig_remove(_, [recorded_signal(1),bad]),sig_pending(P))),
     collect(L)),P-L,[[recorded_signal(2)]-[2]]).
law((sig_atomic((send(1),send(2),send(1),sig_remove(recorded_signal(1),R),sig_pending(P))),
     collect(L)),R-P-L,[[recorded_signal(1),recorded_signal(1)]-[recorded_signal(2)]-[2]]).
law(sig_atomic((thread_signal(main,elsewhere:recorded_signal(1)),sig_remove(_,[]),
                sig_pending(A),elsewhere:sig_pending(B),sig_remove(elsewhere:recorded_signal(_),R))),
    A-B-R,[[elsewhere:recorded_signal(1)]-[recorded_signal(1)]-[elsewhere:recorded_signal(1)]]).
law((sig_block(recorded_signal(_)),send(a),send(b),sig_unblock(recorded_signal(a)),
     sig_pending(P),sig_unblock(recorded_signal(_)),collect(L)),P-L,
    [[recorded_signal(a),recorded_signal(b)]-[a,b]]).
law((sig_block(recorded_signal(a)),send(a),send(b),collect(First),
     sig_pending(P),sig_unblock(_),collect(Last)),First-P-Last,
    [[b]-[recorded_signal(a)]-[a]]).
law((sig_block(recorded_signal(X)),X=2,send(1),sig_pending(P),sig_unblock(_),collect(L)),
    P-L,[[recorded_signal(1)]-[1]]).
law((sig_block(recorded_signal(_)),thread_signal(main,elsewhere:recorded_signal(a)),
     sig_pending(P),sig_unblock(_),collect(L)),P-L,[[]-[other(a)]]).
law((sig_atomic((send(1),sig_block(recorded_signal(_)))),sig_pending(P),
     sig_unblock(_),collect(L)),P-L,[[recorded_signal(1)]-[1]]).
law((sig_block(recorded_signal(a)),sig_block(recorded_signal(b)),send(b),send(a),
     sig_unblock(recorded_signal(a)),collect(A),sig_unblock(_),collect(B)), A-B,[[a]-[b]]).
law((sig_block(recorded_signal(_)),send(foo),garbage_collect,sig_remove(_,M),
     sig_unblock(_),collect(L)),M-L,[[recorded_signal(foo)]-[]]).
law(sig_atomic((dif(V,ban),send(V),sig_pending([recorded_signal(X)]),
                sig_remove(_,[recorded_signal(Y)]),V\==X,X\==Y,\+ X=ban,\+ Y=ban,
                X=allow,Y=different,V=ok)),yes,[yes]).

% The protected recovery runs before the second exception. An
% intervening ordinary call can itself be interrupted.
two :- thread_self(Me),
       sig_atomic((thread_signal(Me,throw(first)),thread_signal(Me,throw(second)))),sleep(0.001).
protected :- catch(two,first,sig_atomic(recorded_signal(first))).
exposed :- catch(two,first,recorded_signal(first)).
indirect :- catch(two,first,call(sig_atomic(recorded_signal(first)))).
trials(G,L) :- catch((call(G),sleep(0.001)),second,recorded_signal(second)),collect(L).
law(trials(protected,L),L,[[first,second]]).
law(trials(exposed,L),L,[[second]]).
law(trials(indirect,L),L,[[second]]).
law(trials(catch(two,first,sig_atomic(recorded_signal(first))),L),L,[[first,second]]).
% A goal that waits for some other variable changes nothing about that.
law((freeze(X,true),trials(protected,L),X=1),L,[[first,second]]).
law((freeze(X,true),trials(exposed,L),X=1),L,[[second]]).
law((freeze(X,true),trials(indirect,L),X=1),L,[[second]]).

% Whether a signal is dealt with at once. What follows a negation or a goal that fails
% is never run, and a collection drops it. The extent of an atomic goal is not affected.
steps(0) :- !.
steps(N) :- M is N-1,steps(M).
when(W) :- garbage_collect,send(s),steps(10),(retract(got(s)) -> W=now ; W=later).
when_negated :- \+ (when(W),nb_setval(when,W),fail).
when_failing :- when(W),nb_setval(when,W),fail.
when_failing.
seen(W) :- collect(_),nb_getval(when,W).
law((when_negated,seen(W)),W,[now]).
law((when_failing,seen(W)),W,[now]).
law((sig_atomic(when_negated),seen(W)),W,[later]).
law((sig_atomic(when_failing),seen(W)),W,[later]).
law((sig_atomic((sig_atomic(true),when_negated)),seen(W)),W,[later]).
law((setup_call_cleanup(when_negated,true,true),seen(W)),W,[later]).
law((setup_call_cleanup(when_failing,true,true),seen(W)),W,[later]).
law((setup_call_cleanup(true,true,when_negated),seen(W)),W,[later]).
law((setup_call_cleanup(true,when_negated,true),seen(W)),W,[now]).
law((sig_atomic(call_with_depth_limit(true,100,_)),when_negated,seen(W)),W,[now]).
law((sig_atomic((call_with_depth_limit(member(_,[1,2]),100,_),!,when_negated)),seen(W)),W,[later]).
% However the goal ends, the extent ends with it.
law((sig_atomic(sig_atomic(true)),when_negated,seen(W)),W,[now]).
law(((sig_atomic(fail) ; when_negated),seen(W)),W,[now]).
law((catch(sig_atomic(throw(x)),x,when_negated),seen(W)),W,[now]).
law((catch(setup_call_cleanup(throw(x),true,true),x,true),when_negated,seen(W)),W,[now]).
law(((setup_call_cleanup(fail,true,true) ; when_negated),seen(W)),W,[now]).
law((member(X,[1,2]),sig_atomic(member(_,[a,b])),X>1,when_negated,seen(W)),W,[now]).

law((thread_create((sig_block(recorded_signal(_)),send(ignored),sig_pending([_])),T,[]),
     thread_join(T,true),collect(L),sig_pending([])),L,[[]]).

% The recovery can be put together by the program.
law((G=sig_atomic(recorded_signal(first)),trials(catch(two,first,G),L)),L,[[first,second]]).
law((G=sig_atomic(recorded_signal(first)),M=user,trials(catch(two,first,M:G),L)),L,[[first,second]]).
law((G=recorded_signal(first),trials(catch(two,first,G),L)),L,[[second]]).

:- initialization((check_laws(posted_signals),halt),main).
