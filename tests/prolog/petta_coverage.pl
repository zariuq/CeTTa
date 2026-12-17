% Optional reference probe for the patched SWI 10.1.21 VM. A direct
% call site and entry into a clause are separate observations. Neither
% counts inlined or meta-called foreign primitives with no visible site.
:- module(petta_coverage, [start/0]).

start :-
    '$cov_start'(Level),
    at_halt(petta_coverage:finish(Level)).

callee(i_call(P), P).
callee(i_depart(P), P).
callee(i_callm(_,P), P).
callee(i_departm(_,P), P).

observed(Ref, site, Pred) :-
    '$cov_data'(call_site(Ref, Next), Entered, _),
    Entered > 0,
    '$break_pc'(Ref, PC, End), End = Next,
    '$fetch_vm'(Ref, PC, _, Instruction),
    callee(Instruction, Pred).
observed(Ref, clause, Name/Arity) :-
    '$cov_data'(clause(Ref), Entered, _),
    Entered > 0,
    clause_property(Ref, predicate(_:Name/Arity)).

row(File, Kind, Pred) :-
    observed(Ref, Kind, Pred),
    clause_property(Ref, file(Source)),
    file_base_name(Source, File).

finish(Level) :-
    '$cov_stop'(Level),
    getenv('PETTA_COVERAGE_OUTPUT', Path),
    setof(row(File, Kind, Pred), row(File, Kind, Pred), Rows),
    setup_call_cleanup(open(Path, write, Out, [encoding(utf8)]),
        forall(member(row(F, K, P), Rows),
               format(Out, '~w\t~w\t~q~n', [F,K,P])),
        close(Out)).
