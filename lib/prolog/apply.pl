:- module(apply, [maplist/2, maplist/3, maplist/4, maplist/5,
                  foldl/4, foldl/5, foldl/6, foldl/7, scanl/4, scanl/5, scanl/6, scanl/7,
                  include/3, exclude/3, partition/4, partition/5, convlist/3]).

:- autoload(library(error)).
:- meta_predicate include(1,+,-),
                  exclude(1,+,-),
                  partition(1,+,-,-),
                  partition(2,+,-,-,-),
                  convlist(2,+,-),
                  maplist(1,?),
                  maplist(2,?,?),
                  maplist(3,?,?,?),
                  maplist(4,?,?,?,?),
                  foldl(3,+,+,-),
                  foldl(4,+,+,+,-),
                  foldl(5,+,+,+,+,-),
                  foldl(6,+,+,+,+,+,-),
                  scanl(3,+,+,-),
                  scanl(4,+,+,+,-),
                  scanl(5,+,+,+,+,-),
                  scanl(6,+,+,+,+,+,-).

maplist(_, []).
maplist(F, [X|Xs]) :- call(F, X), maplist(F, Xs).
maplist(_, [], []).
maplist(F, [X|Xs], [Y|Ys]) :- call(F, X, Y), maplist(F, Xs, Ys).
maplist(_, [], [], []).
maplist(F, [X|Xs], [Y|Ys], [Z|Zs]) :- call(F, X, Y, Z), maplist(F, Xs, Ys, Zs).
maplist(_, [], [], [], []).
maplist(F, [X|Xs], [Y|Ys], [Z|Zs], [W|Ws]) :-
    call(F, X, Y, Z, W), maplist(F, Xs, Ys, Zs, Ws).

foldl(_, [], A, A).
foldl(F, [X|Xs], A, B) :- call(F, X, A, T), foldl(F, Xs, T, B).
foldl(_, [], [], A, A).
foldl(F, [X|Xs], [Y|Ys], A, B) :- call(F, X, Y, A, T), foldl(F, Xs, Ys, T, B).
foldl(_, [], [], [], A, A).
foldl(F, [X|Xs], [Y|Ys], [Z|Zs], A, B) :-
    call(F, X, Y, Z, A, T), foldl(F, Xs, Ys, Zs, T, B).
foldl(_, [], [], [], [], A, A).
foldl(F, [X|Xs], [Y|Ys], [Z|Zs], [W|Ws], A, B) :-
    call(F, X, Y, Z, W, A, T), foldl(F, Xs, Ys, Zs, Ws, T, B).

include(_, [], []).
include(F, [X|Xs], Ys) :-
    ( call(F, X) -> Ys = [X|Rest] ; Ys = Rest ),
    include(F, Xs, Rest).

exclude(_, [], []).
exclude(F, [X|Xs], Ys) :-
    ( call(F, X) -> Ys = Rest ; Ys = [X|Rest] ),
    exclude(F, Xs, Rest).

partition(_, [], [], []).
partition(F, [X|Xs], Yes, No) :-
    ( call(F, X) -> Yes = [X|Ys], No = Ns ; Yes = Ys, No = [X|Ns] ),
    partition(F, Xs, Ys, Ns).

% F tells for each element on which side of the middle it falls: <, = or >.
partition(_, [], [], [], []).
partition(F, [X|Xs], Less, Equal, Greater) :-
    call(F, X, Order),
    ( Order = (<) -> Less = [X|Ls], Equal = Es, Greater = Gs
    ; Order = (=) -> Less = Ls, Equal = [X|Es], Greater = Gs
    ; Order = (>) -> Less = Ls, Equal = Es, Greater = [X|Gs]
    ; must_be(oneof([<,=,>]), Order) ),
    partition(F, Xs, Ls, Es, Gs).

convlist(_, [], []).
convlist(F, [X|Xs], Ys) :-
    ( call(F, X, Y) -> Ys = [Y|Rest] ; Ys = Rest ),
    convlist(F, Xs, Rest).

% A fold that keeps every intermediate value. F is called before the list of the values is looked at.
scanl(F, Xs, A, [A|Bs]) :- scan(Xs, F, A, Bs).
scan([], _, _, []).
scan([X|Xs], F, A, Bs) :- call(F, X, A, B), Bs = [B|Rest], scan(Xs, F, B, Rest).
scanl(F, Xs, Ys, A, [A|Bs]) :- scan(Xs, Ys, F, A, Bs).
scan([], [], _, _, []).
scan([X|Xs], [Y|Ys], F, A, Bs) :- call(F, X, Y, A, B), Bs = [B|Rest], scan(Xs, Ys, F, B, Rest).
scanl(F, Xs, Ys, Zs, A, [A|Bs]) :- scan(Xs, Ys, Zs, F, A, Bs).
scan([], [], [], _, _, []).
scan([X|Xs], [Y|Ys], [Z|Zs], F, A, Bs) :-
    call(F, X, Y, Z, A, B), Bs = [B|Rest], scan(Xs, Ys, Zs, F, B, Rest).
scanl(F, Xs, Ys, Zs, Ws, A, [A|Bs]) :- scan(Xs, Ys, Zs, Ws, F, A, Bs).
scan([], [], [], [], _, _, []).
scan([X|Xs], [Y|Ys], [Z|Zs], [W|Ws], F, A, Bs) :-
    call(F, X, Y, Z, W, A, B), Bs = [B|Rest], scan(Xs, Ys, Zs, Ws, F, B, Rest).
