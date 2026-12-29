/* Read or change a set of debugger ports. Evaluate the entire request
 * against a tentative mask before changing the current execution. */
:- module(system_tracing, [leash/1, visible/1]).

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
