:- module(apply, [maplist/2, maplist/3, maplist/4, maplist/5,
                  foldl/4, foldl/5, foldl/6, foldl/7,
                  include/3, exclude/3, partition/4]).

:- meta_predicate include(1,?,?),
                  exclude(1,?,?),
                  partition(1,?,?,?),
                  maplist(1,?),
                  maplist(2,?,?),
                  maplist(3,?,?,?),
                  maplist(4,?,?,?,?),
                  foldl(3,?,?,?),
                  foldl(4,?,?,?,?),
                  foldl(5,?,?,?,?,?),
                  foldl(6,?,?,?,?,?,?).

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
