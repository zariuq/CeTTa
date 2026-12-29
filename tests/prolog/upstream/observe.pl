% Observe entry into each original declaration. Always fail the hook so
% the ordinary test reporter still produces its numbered verdicts.
:- module(cetta_test_observer, []).
:- multifile user:message_hook/3.

user:message_hook(plunit(begin(Unit:_, _:Line, Number/_)), _, _) :-
    ( Number = forall(_, Parent-Child) -> true ; Parent = Number, Child = 0 ),
    setup_call_cleanup(open('began.tsv',append,S,[encoding(utf8)]),
        format(S,'~w\t~w\t~w\t~w~n',[Unit,Line,Parent,Child]),close(S)),
    fail.
