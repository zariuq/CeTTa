% Goals that run when the system halts: at_halt/1, cancel_halt/1.
:- module(system_halting, [at_halt/1, cancel_halt/1, '$run_at_halt'/1]).
:- meta_predicate at_halt(0).
:- multifile hook/1.
:- dynamic hook/1.

/* The last goal that was registered runs first. The goals of a file's own
 * directives come after them, in the order of the file: they belong to the
 * file and are replaced when it is loaded again. */
at_halt(Goal) :-
    (   '$own_directive'(at_halt(_))
    ->  compile_aux_clauses([system_halting:hook(Goal)])
    ;   asserta(hook(Goal))
    ).

cancel_halt(Reason) :- throw(cancel_halt(Reason)).

% '$run_at_halt'(+Status): the engine calls it before it ends. It fails if
% one of the goals has cancelled the halt; that goal stays registered.
'$run_at_halt'(Status) :-
    Exit is Status /\ 255,
    create_prolog_flag(exit_status, Exit, [type(integer)]),
    \+ ( clause(hook(Goal), true, Reference),
         run(Goal, End),
         ( End == cancelled -> true ; erase(Reference), End == halted ),
         !,
         End == cancelled
       ).

run(Goal, End) :-
    (   catch(Goal, Ball, true)
    ->  ( var(Ball) -> End = next ; ended(Ball, End) )
    ;   print_message(warning, goal_failed(at_halt, Goal)),
        End = next
    ).

ended(cancel_halt(Reason), End) :- !,
    print_message(informational, cancel_halt(Reason)),
    End = cancelled.
ended(unwind(What), End) :- !,
    (   ( What = halt(_) ; What == abort )
    ->  true
    ;   print_message(error, unhandled_exception(unwind(What)))
    ),
    End = halted.
ended(Ball, next) :- print_message(error, Ball).
