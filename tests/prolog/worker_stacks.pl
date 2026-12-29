% A worker owns its stack. Sharing its clauses with the parent does
% not lend the parent any stack space when the parent calls them.
:- use_module(laws).
:- dynamic saved/0.

equation(local,X=X).
equation(singletons,_=_).
equation(constant,true).
goals(0,_,true) :- !.
goals(N,Kind,(G,Rest)) :- equation(Kind,G), M is N-1, goals(M,Kind,Rest).
save(Kind,N) :- goals(N,Kind,Body), assertz((saved :- Body)).

from_worker(Kind,N,Result) :-
    current_prolog_flag(stack_limit,Original),
    setup_call_cleanup(set_prolog_flag(stack_limit,1000000),
        ( thread_create(save(Kind,N),Id,[stack_limit(1000000000)]),
          thread_join(Id,true),current_prolog_flag(stack_limit,1000000),
          catch(setup_call_cleanup(true,(saved,Result=ok),true),
                error(resource_error(stack),_),Result=limit)
        ),
        ( set_prolog_flag(stack_limit,Original),retractall(saved) )).

law(from_worker(local,2000,R),R,[ok]).
law(from_worker(local,140000,R),R,[limit]).
law(from_worker(singletons,140000,R),R,[ok]).
law(from_worker(constant,140000,R),R,[ok]).

:- initialization((check_laws(worker_stacks),halt),main).
