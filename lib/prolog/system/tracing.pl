/* What the debugger stops at, and the hook that sees exceptions. */
:- module(system_tracing, [leash/1, visible/1, '$raised'/5]).

/* '$raised'(+Ball, -Passed, +Frame, +Catcher, +Debug): the machine calls this for an exception
 * if the program has prolog:prolog_exception_hook/5. The goal that raised it is the one of Frame, and
 * Catcher is the frame of the catch/3 that will get it, or none. What the hook raises itself counts
 * as the exception from then on. */
'$raised'(Ball, Passed, Frame, Catcher, Debug) :-
    (   catch(prolog:prolog_exception_hook(Ball, Passed0, Frame, Catcher, Debug), Passed0, true),
        nonvar(Passed0)
    ->  Passed = Passed0
    ;   Passed = Ball
    ).

/* Read or change a set of debugger ports. Evaluate the entire request
 * against a tentative mask before changing the current execution. */

leash(Spec) :-
    '$leash'(Before,Before),
    '$flag_mask'(mask,Spec,Before,After),
    '$leash'(_,After).

visible(Spec) :-
    '$visible'(Before,Before),
    '$flag_mask'(mask,Spec,Before,After),
    '$visible'(_,After).

mask(_,Name,N) :-
    ( port(Name,M) -> N=M ; throw(error(domain_error(port_name,Name),_)) ).

port(call,1).
port(exit,2).
port(fail,4).
port(redo,8).
port(unify,16).
port(break,32).
port(cut_call,64).
port(cut_exit,128).
port(exception,256).
port(cut,192).
port(all,63).
port(full,47).
port(half,45).
