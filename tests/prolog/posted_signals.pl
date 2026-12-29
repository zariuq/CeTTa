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
law((thread_create((sig_block(recorded_signal(_)),send(ignored),sig_pending([_])),T,[]),
     thread_join(T,true),collect(L),sig_pending([])),L,[[]]).

:- initialization((check_laws(posted_signals),halt),main).
