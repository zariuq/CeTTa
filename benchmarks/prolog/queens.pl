% One row per column. Select each unused row in order and rule out the
% diagonals against queens already placed in the preceding columns.
queens(Board) :- place([1,2,3,4,5,6,7,8], [], Board).

place([], Board, Board).
place(Rows, Placed, Board) :-
    take_row(Row, Rows, Remaining),
    safe_row(Placed, Row, 1),
    place(Remaining, [Row|Placed], Board).

take_row(Row, [Row|Rows], Rows).
take_row(Row, [Other|Rows], [Other|Remaining]) :-
    take_row(Row, Rows, Remaining).

safe_row([], _, _).
safe_row([Previous|Placed], Row, Gap) :-
    abs(Row-Previous) =\= Gap,
    Next is Gap+1,
    safe_row(Placed, Row, Next).
