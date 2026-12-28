/* Predicates of the first Prolog systems that have another name today. */
:- module(edinburgh, [debug/0, nodebug/0, trace/0, tracing/0, notrace/0, notrace/1,
                      display/1, display/2, fileerrors/2, reconsult/1, unknown/2]).
:- meta_predicate reconsult(:), unknown(:, :), notrace(0).

debug :- set_prolog_flag(debug, true).
nodebug :- set_prolog_flag(debug, false).
trace :- use_module(library(prolog_breakpoints),[]), debug, '$trace_mode'(_,true).
tracing :- '$trace_mode'(true,true).
notrace :- '$trace_mode'(_,false).
notrace(Goal) :-
    setup_call_cleanup(('$trace_mode'(Before,false),current_prolog_flag(debug,Debug),nodebug),
                       once(Goal),
                       (set_prolog_flag(debug,Debug),'$trace_mode'(_,Before))).

/* A term without operators, with its lists as the compounds they are. */
display(Term) :- current_output(Stream), display(Stream, Term).
display(Stream, Term) :- write_term(Stream, Term, [quoted(true), ignore_ops(true), no_lists(true)]).

fileerrors(Old, New) :- current_prolog_flag(fileerrors, Old), set_prolog_flag(fileerrors, New).

reconsult(Files) :- load_files(Files, []).

/* What happens when a predicate is missing, under the old names: the call
 * fails, or it leads to the debugger, where an error is raised today. */
unknown(M:Old, M:New) :-
    current_prolog_flag(M:unknown, Now),
    ( Now == fail -> Old = fail ; Old = trace ),
    ( New = trace -> Then = error ; New = fail, Then = fail ),
    set_prolog_flag(M:unknown, Then).
