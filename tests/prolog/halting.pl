% Goals that at_halt/1 registers: they run when this program ends, and the
% last one says whether all was as it should be.
:- dynamic done/1.
:- multifile user:message_hook/3.

user:message_hook(goal_failed(at_halt, Goal), warning, _) :- note(failed(Goal)).
user:message_hook(oops(X), error, _) :- note(message(X)).

note(X) :- assertz(done(X)).

expected([
    last(2), last(1), added, message(ball), failed(user:fail), failed(m:fail), status(0), copy(f(_, _)), once(1), halt,
    first, qualified, within, in_file(1), message(directive), in_file(2), in_file(3)
]).

% Those of the file's own directives come last, in the order of the file.
:- at_halt(note(in_file(1))).
:- at_halt(throw(oops(directive))).
:- at_halt(note(in_file(2))).

% Such a directive can come from another sentence. A call within a directive and one
% with a module before it are like any other call.
term_expansion((:- one_more), (:- at_halt(note(in_file(3))))).
:- one_more.
register(What) :- at_halt(note(What)).
:- register(within).
:- user:at_halt(note(qualified)).

:- at_halt(report).

% After a halt that was cancelled the program ends with status 1.
report :- done(wrong), !.
report :-
    findall(X, done(X), Found), expected(Expected),
    (   Found =@= Expected
    ->  length(Found, N), format("PASS: ~d laws of halting~n", [N])
    ;   format("FAIL: ~q~n", [Found]), note(wrong),
        cancel_halt(wrong)
    ).

:- initialization(main).

main :-
    at_halt(note(first)),
    catch(cancel_halt(because), Ball, true),
    ( Ball == cancel_halt(because) -> at_halt(note(halt)) ; true ),
    at_halt(( member(X, [1, 2, 3]), note(once(X)) )),
    Copy = f(Y, _), at_halt(note(copy(Copy))), Y = x,
    at_halt(( current_prolog_flag(exit_status, Status), note(status(Status)) )),
    at_halt(m:fail),
    at_halt(fail),
    at_halt(throw(oops(ball))),
    at_halt(( note(added), at_halt(note(never)) )),
    at_halt(note(last(1))), at_halt(note(last(2))),
    halt.
