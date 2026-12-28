libpl_phase_value(called).
libpl_opaque_empty([]).
libpl_opaque_size(List, Size) :- length(List, Size).
libpl_opaque_head([Head|_], Head).
libpl_opaque_tail([_|Tail], Tail).
libpl_opaque_cons(Head, Tail, [Head|Tail]).
libpl_choices(_, Value) :-
    flag(libpl_choice_runs, N, N + 1),
    libpl_choice_value(Value).
libpl_choice_value(7).
libpl_choice_value("kept").
libpl_choice_value([term]).
libpl_call_count(N) :- flag(libpl_choice_runs, N, N).
libpl_slots(X, [one, X]).
libpl_slots(X, Y, Z, [three, X, Y, Z]).
