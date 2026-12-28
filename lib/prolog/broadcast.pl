/* Messages that one part of a program sends without knowing who listens. */
:- module(broadcast, [
    listen/2, listen/3, unlisten/1, unlisten/2, unlisten/3, listening/3, broadcast/1, broadcast_request/1]).
:- meta_predicate listen(+, 0), listen(+, +, 0), unlisten(+, +, 0).

/* listener(Owner, Template, Goal), the latest first. */
:- dynamic listener/3.

/* Without an owner a goal belongs to its module. What is there already, or included in what is there,
 * is not added again. */
listen(Template, Goal) :- strip_module(Goal, Module, _), listen(Module, Template, Goal).
listen(Owner, Template, Goal) :-
    strip_module(Goal, Module, Plain), New = listener(Owner, Template, Module:Plain),
    ( included(New) -> true ; asserta(New) ).
included(New) :-
    copy_term(New, Instance), clause(Instance, true, Clause), clause(Old, true, Clause),
    subsumes_term(Old, New).

unlisten(Owner) :- retractall(listener(Owner, _, _)).
unlisten(Owner, Template) :- retractall(listener(Owner, Template, _)).
unlisten(Owner, Template, Goal) :-
    strip_module(Goal, Module, Plain), retractall(listener(Owner, Template, Module:Plain)).

listening(Owner, Template, Goal) :- listener(Owner, Template, Goal).

/* A message goes to everybody who listens, whatever comes of it; a request is answered by one after the
 * other. */
broadcast(Message) :- ( listener(_, Message, Goal), once(Goal), fail ; true ).
broadcast_request(Message) :- listener(_, Message, Goal), call(Goal).
