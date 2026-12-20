:- module(ordsets, [ord_union/3, ord_intersection/3, ord_subtract/3, ord_memberchk/2]).

% Merge two lists in standard term order. Equal elements contribute once.
ord_union([], Bs, Bs) :- !.
ord_union(As, [], As) :- !.
ord_union([A|As], [B|Bs], Union) :-
    ( A @< B -> Union = [A|Rest], ord_union(As, [B|Bs], Rest)
    ; B @< A -> Union = [B|Rest], ord_union([A|As], Bs, Rest)
    ; Union = [A|Rest], ord_union(As, Bs, Rest) ).

ord_memberchk(Key, [K|Ks]) :-
    ( Key == K -> true ; K @< Key, ord_memberchk(Key, Ks) ).

% Merge without unifying the elements, including non-ground keys.
ord_intersection(Xs, Ys, Common) :- retain(Xs, Ys, equal, Common).
ord_subtract(Xs, Ys, Difference) :- retain(Xs, Ys, less, Difference).

retain([], _, _, []) :- !.
retain(Xs, [], Which, Result) :- !, ( Which == less -> Result = Xs ; Result = [] ).
retain([X|Xs], [Y|Ys], Which, Result) :-
    ( Y @< X -> retain([X|Xs], Ys, Which, Result)
    ; ( X == Y -> Rel = equal, Tail = Ys ; Rel = less, Tail = [Y|Ys] ),
      ( Rel == Which -> Result = [X|Rest] ; Result = Rest ),
      retain(Xs, Tail, Which, Rest) ).
