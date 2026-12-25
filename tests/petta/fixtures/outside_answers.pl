% Relations that write a line to a file before they answer.
noted(File, Line) :-
    atom_string(Name, File), open(Name, append, Stream), writeln(Stream, Line), close(Stream).

rolls(File, X, R) :- noted(File, rolls), member(X-R, [one-1, two-2, three-3]).
either(File, X, R) :- noted(File, either), ( R = open(X) ; dif(X, one), R = other ).
numbers(File, N) :- noted(File, numbers), member(N, [1, 2, 3]).
nobody(File, _) :- noted(File, nobody), fail.
list_note(File, R) :- noted(File, list_note), member(R, [a, b]).
raises(File, R) :- noted(File, raises), ( R = 1 ; throw(error(late, control)) ).
