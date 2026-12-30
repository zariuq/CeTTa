:- module(xsb_ordsets, [ord_setproduct/3]).
:- reexport(library(ordsets)).
% All pairs of an element of the first set with one of the second, again in order.
ord_setproduct(As, Bs, Pairs) :- pairs(As, Bs, Pairs).
pairs([], _, []).
pairs([A|As], Bs, Pairs) :- with(Bs, A, Pairs, Rest), pairs(As, Bs, Rest).
with([], _, Rest, Rest).
with([B|Bs], A, [A-B|Pairs], Rest) :- with(Bs, A, Pairs, Rest).
