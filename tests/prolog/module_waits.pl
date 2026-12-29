% Database notifications are hints. The goal runs again under its
% module lock and only the successful trial may return bindings.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic item/1, other/0, elsewhere:item/1.

law(thread_wait(member(X,[a,b]),[]), X, [a]).
law(thread_update(member(X,[a,b]),[]), X, [a]).
law(thread_wait(true,[modified(M)]), M, [[]]).
law(thread_wait(true,[timeout(0)]), ok, [ok]).
law(thread_wait(fail,[timeout(0)]), ok, []).
law(thread_wait(true,[timeout(-1)]), ok, []).
law(thread_wait(true,[deadline(1)]), ok, []).
law(thread_wait(true,[wait_preds([foo//1])]), ok, [ok]).
law(thread_wait(true,[wait_preds([_])]), ok, raises(instantiation_error)).
law(thread_wait(true,[wait_preds([p])]), ok, raises(type_error(predicate_indicator,p))).
law(thread_wait(true,[wait_preds([-(elsewhere:item/1)])]), ok,
    raises(permission_error(thread_wait,external_procedure,elsewhere:item/1))).
law(thread_wait(true,[modified(old)]), ok, raises(uninstantiation_error(old))).
law(thread_wait(true,[db(bad)]), ok, raises(type_error(bool,bad))).
law(thread_wait(true,[retry_every(bad)]), ok, raises(type_error(float,bad))).
law(thread_wait(true,[timeout(bad)]), ok, raises(type_error(float,bad))).
law(thread_wait(true,[module(_)]), ok, raises(instantiation_error)).
law(thread_update(true,[notify(bad)]), ok, raises(domain_error(notify_option,bad))).
law(thread_update(true,[notify(2)]), ok, raises(type_error(atom,2))).
law(thread_update(true,[notify(_)]), ok, raises(instantiation_error)).
law(transaction(thread_wait(true,[])), ok, raises(permission_error(thread,wait,true))).
law(snapshot(thread_wait(true,[])), ok, raises(permission_error(thread,wait,true))).
law(thread_wait(thread_wait(true,[module(elsewhere)]),[]), ok, [ok]).
law(thread_update(thread_update(true,[]),[]), ok, [ok]).
law(thread_wait(thread_update(true,[]),[]), ok, [ok]).
law((catch(thread_update(throw(ball),[]),ball,true),thread_wait(true,[])), ok, [ok]).
law((catch(thread_wait(throw(ball),[]),ball,true),thread_update(true,[])), ok, [ok]).
law((thread_wait(assertz(item(inside)),[wait_preds([item/1])]),retract(item(X))),X,[inside]).

% Start the writer only on the first trial. No sleeps are needed to
% ensure that publication happens after the initial generation.
trial(Writer,Goal) :-
    ( nb_getval(tried,true) -> call(Goal)
    ; nb_setval(tried,true), thread_send_message(Writer,start), fail ).
publish(Action,Goal,Opts,Changed) :-
    nb_setval(tried,false),
    setup_call_cleanup(
        thread_create((thread_get_message(start),call(Action)),Writer,[]),
        thread_wait(trial(Writer,Goal),[modified(Changed),timeout(3),retry_every(10)|Opts]),
        (thread_join(Writer,true),nb_delete(tried))).
clear :- retractall(item(_)),retractall(other),retractall(elsewhere:item(_)).

law((clear,publish(assertz(item(yes)),item(V),[wait_preds([item/1,item/1])],M)),
    V-M,[yes-[item/1,item/1]]).
law((clear,publish(assertz(item(yes)),item(V),[wait_preds([+(item/1)])],M)),
    V-M,[yes-[item/1]]).
law((clear,assertz(item(x)),publish(retract(item(x)),\+item(_),[wait_preds([-(item/1)])],M)),
    M,[[item/1]]).
law((clear,publish(transaction((assertz(other),assertz(item(yes)))),(item(V),other),
                 [wait_preds([item/1,other/0])],M)), V-M,[yes-[item/1,other/0]]).
law((clear,publish((assertz(other),assertz(item(yes))),(item(V),other),
                 [wait_preds([other/0,item/1])],M)), V-M,[yes-[other/0,item/1]]).
law((clear,publish((snapshot(assertz(item(hidden))),assertz(other)),(other,\+item(_)),
                 [wait_preds([other/0,item/1])],M)), M,[[other/0]]).
law((clear,publish(((transaction((assertz(item(hidden)),fail));true),assertz(other)),
                 (other,\+item(_)),[wait_preds([item/1,other/0])],M)), M,[[other/0]]).
law((clear,publish(assertz(elsewhere:item(x)),elsewhere:item(V),
                 [module(elsewhere),wait_preds([item/1])],M)), V-M,[x-[elsewhere:item/1]]).
law((clear,publish(assertz(item(x)),item(_),[db(true),wait_preds([other/0])],M)), M,[[]]).
law((clear,publish(thread_update(assertz(item(x)),[notify(broadcast)]),item(_),[db(false)],M)), M,[[]]).
law((clear,publish(thread_update(assertz(item(x)),[notify(signal)]),item(_),[db(false)],M)), M,[[]]).
law((clear,publish(thread_update(true,[]),true,[db(false)],M)), M,[[]]).
law((nb_setval(first,true),
     thread_wait((nb_getval(first,B),(B==true -> nb_setval(first,false),X=no,fail ; X=yes)),
                 [db(false),retry_every(0.01),timeout(2)]),nb_delete(first)), X,[yes]).
law((clear,garbage_collect,thread_wait(true,[]),thread_update(true,[])),ok,[ok]).

:- initialization((check_laws(module_waits),halt),main).
