% case(Clause, Goal, Term, Expected) says what a goal gives in ISO Prolog: the
% list of Term for each answer, up to the names of variables, or raises(Error)
% for the first argument of error/2. Clause is the part of the standard.

outcome(Goal, Term, Outcome) :-
    catch(findall(Term, Goal, Outcome), error(Formal, _), Outcome = raises(Formal)).
agrees(raises(Got), raises(Expected)) :- subsumes_term(Expected, Got).
agrees([], []).
agrees([X|Xs], [Y|Ys]) :- subsumes_term([X|Xs], [Y|Ys]), subsumes_term([Y|Ys], [X|Xs]).

differs(Clause) :-
    case(Clause, Goal, Term, Expected),
    outcome(Goal, Term, Got),
    \+ agrees(Got, Expected),
    writeq(Clause), write(': '), writeq(Goal), nl,
    write('    expected '), writeq(Expected), nl,
    write('    found    '), writeq(Got), nl.
count([], N, N).
count([_|Xs], N0, N) :- N1 is N0+1, count(Xs, N1, N).
% The second line of the report names the parts of the standard that had a case.
check_cases(Of) :-
    findall(Clause, differs(Clause), Wrong),
    findall(Clause, case(Clause, _, _, _), Cases),
    count(Cases, 0, N), sort(Cases, Parts),
    ( Wrong = [] -> write('PASS: '), write(N), write(' cases of '), write(Of), nl, show(Parts), nl, halt
    ; halt(1) ).
show([]).
show([Part|Parts]) :- write(Part), put_char(' '), show(Parts).

member_of(X, [X|_]).
member_of(X, [_|Xs]) :- member_of(X, Xs).
joined([], Ys, Ys).
joined([X|Xs], Ys, [X|Zs]) :- joined(Xs, Ys, Zs).
