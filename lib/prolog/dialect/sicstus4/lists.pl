% SICStus 4 list operations. The whole list precedes a prefix or
% suffix. Distinct ways of ending a subsequence are observable on retry.
:- module(sicstus4_lists,
    [ append_length/3, append_length/4, cons/3, head/2, is_list/1, keys_and_values/3,
      last/3, prefix/2, prefix_length/3, proper_prefix/2, proper_prefix_length/3,
      proper_suffix/2, proper_suffix_length/3, remove_dups/2, rev/2,
      scanlist/4, scanlist/5, scanlist/6, shorter_list/2, sublist/3, sublist/4, sublist/5,
      subseq/3, subseq0/2, subseq1/2, suffix/2, suffix_length/3, sumlist/2, tail/2 ]).
:- reexport(library(lists),
    [ append/2, clumped/2, delete/3, last/2, max_member/2, max_member/3,
      min_member/2, min_member/3, nextto/3, nth0/3, nth0/4, nth1/3, nth1/4,
      permutation/2, proper_length/2, reverse/2, same_length/2, select/3,
      select/4, selectchk/3, selectchk/4 ]).
:- reexport(library(apply),
    [ convlist/3, exclude/3, include/3, maplist/2, maplist/3, maplist/4, partition/5 ]).
:- reexport(library(clpfd), [transpose/2]).
:- reexport(library(dialect/sicstus/lists), [same_length/3]).
:- use_module(library(lists), [append/3,list_to_set/2,sum_list/2]).
:- use_module(library(apply), [foldl/4,foldl/5,foldl/6]).
:- use_module(library(pairs), [pairs_keys_values/3]).
:- meta_predicate scanlist(3,?,?,?), scanlist(4,?,?,?,?), scanlist(5,?,?,?,?,?).

cons(H,T,[H|T]).
head([H|_],H).
tail([_|T],T).
last(Front,Last,List) :- append(Front,[Last],List).
rev(List,Reversed) :- reverse(List,Reversed).
remove_dups(List,Set) :- list_to_set(List,Set).
keys_and_values(Pairs,Keys,Values) :- pairs_keys_values(Pairs,Keys,Values).
sumlist(List,Total) :- sum_list(List,Total).

scanlist(F,Xs,A,B) :- foldl(F,Xs,A,B).
scanlist(F,Xs,Ys,A,B) :- foldl(F,Xs,Ys,A,B).
scanlist(F,Xs,Ys,Zs,A,B) :- foldl(F,Xs,Ys,Zs,A,B).

append_length(Tail,List,N) :- append_length(_,Tail,List,N).
append_length(Front,Tail,List,N) :-
    ( var(N) -> append(Front,Tail,List), length(Front,N)
    ; length(Front,N), append(Front,Tail,List) ).

prefix(List,Front) :- append(Front,_,List).
proper_prefix(List,Front) :- append(Front,[_|_],List).
suffix(List,Tail) :- append(_,Tail,List).
proper_suffix([_|Xs],Tail) :- suffix(Xs,Tail).
prefix_length(List,Front,N) :- append_length(Front,_,List,N).
proper_prefix_length(List,Front,N) :- append_length(Front,[_|_],List,N).
suffix_length(List,Tail,N) :- suffix(List,Tail), length(Tail,N).
proper_suffix_length([_|Xs],Tail,N) :- suffix_length(Xs,Tail,N).
shorter_list([],[_|_]).
shorter_list([_|Xs],[_|Ys]) :- shorter_list(Xs,Ys).

sublist(List,Part,Before) :- sublist(List,Part,Before,_).
sublist(List,Part,Before,Length) :- sublist(List,Part,Before,Length,_).
sublist(List,Part,Before,Length,After) :-
    append_length(Rest,List,Before),
    append_length(Part,Tail,Rest,Length),
    length(Tail,After).

% End here, take the next element, or put it in the complement.
% Cutting off the last choice when Part is empty would lose answers.
subseq(List,[],List).
subseq([X|Xs],[X|Ys],Tail) :- subseq(Xs,Ys,Tail).
subseq([X|Xs],Ys,[X|Tail]) :- subseq(Xs,Ys,Tail).
subseq0(List,Part) :- subseq(List,Part,_).
subseq1(List,Part) :- subseq(List,Part,Rest), Rest \== [].
