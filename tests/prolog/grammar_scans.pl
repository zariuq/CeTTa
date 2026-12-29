% A closed cursor consumes one terminal per committed transition. The
% final identity clause returns the existing suffix. Other orders and
% goals retain their alternatives, cuts and effects.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- dynamic noticed/1.
:- discontiguous law/3.
:- include(grammar_expanded).

spaces --> [32],!,spaces.
spaces --> [9],!,spaces.
spaces --> [].
upper --> [C], { nonvar(C), code_type(C,upper) }.
caps --> upper,!,caps.
caps --> [].
figures --> [C], { integer(C), code_type(C,digit) },!,figures.
figures --> [].
any --> [_],!,any.
any --> [].
symbols --> [955],!,symbols.
symbols --> [8704],!,symbols.
symbols --> [128075],!,symbols.
symbols --> [].

law(phrase(spaces,[32,9,32,8,32],R),R,[[8,32]]).
law(phrase(spaces,[],R),R,[[]]).
law(phrase(spaces,[88],R),R,[[88]]).
law(phrase(spaces,[9,32,9]),yes,[yes]).
law(phrase(spaces,[9,32],[32]),yes,[]).
law(phrase(spaces,[X,8],R),X-R,[32-[8]]).
law(phrase(caps,[65,90,97],R),R,[[97]]).
law(phrase(caps,[65,937,97],R),R,[[97]]).
law(phrase(figures,[57,48,57,101],R),R,[[101]]).
law(phrase(figures,[49,a],R),R,[[a]]).
law(phrase(any,[49,50,51],R),R,[[]]).
law(phrase(symbols,[955,128075,8704,955,956],R),R,[[956]]).
law(phrase(caps,[937,65,90,937,955],R),R,[[955]]).
law(phrase(blanks,[8195,32,12288,160,9,955],R),R,[[955]]).
law(phrase(blanks,[9,10,32,8195,12288,8704],R),R,[[8704]]).
law(phrase(blanks,[8195,55296],_),no,raises(type_error(character_code,55296))).
law(phrase(blanks,[32,1114112],_),no,raises(type_error(character_code,1114112))).
law(phrase(blanks,[160,-1],R),R,[[-1]]).
law(phrase(any,[55296,57343,1114112],R),R,[[]]).
law(phrase(blanks,[9,10,13,32,65],R),R,[[65]]).
law(phrase(whites,[32,9,10,65],R),R,[[10,65]]).
law((L=[32,32,66], L=[_,_|T], phrase(spaces,L,R), same_term(R,T)),yes,[yes]).
law((freeze(R,assertz(noticed(R))),phrase(spaces,[9,32,67],R),
     findall(Y,retract(noticed(Y)),Ys)),R-Ys,[[67]-[[67]]]).
law((call_cleanup(phrase(caps,[65,90,49],R),Done=true),Done==true),R,[[49]]).
law((findall(R,(member(_, [a,a]), phrase(spaces,[9,98],R)),Rs)),Rs,[[[98],[98]]]).
law(skip_codes([97,98,97,90],R),R,[[90]]).

% A missing cut makes shorter prefixes additional answers.
choices --> [32],choices.
choices --> [].
law(phrase(choices,[32,32,65],R),R,[[65],[32,65],[32,32,65]]).
law(uncommitted([97,97,88],R),R,[[88],[97,88],[97,97,88]]).

% Nullable first, an action before a terminal, an overlapping class,
% and a cut before its guard are four different reasons to fall back.
early --> [].
early --> [32],!,early.
law(phrase(early,[32,5],R),R,[[32,5],[5]]).
noisy --> { assertz(noticed(try)) }, [32],!,noisy.
noisy --> [].
law((phrase(noisy,[32,65],R),findall(X,retract(noticed(X)),L)),R-L,[[65]-[try,try]]).
overlap --> [48],!,overlap.
overlap --> [C], {code_type(C,digit)},!,overlap.
overlap --> [].
law(phrase(overlap,[48,49,65],R),R,[[65]]).
crossing --> [937],!,crossing.
crossing --> [C], {code_type(C,upper)},!,crossing.
crossing --> [].
law(phrase(crossing,[937,90,955],R),R,[[955]]).
too_soon --> [C],!,{code_type(C,digit)},too_soon.
too_soon --> [].
law(phrase(too_soon,[49,65],R),R,[]).
late_error --> [X],{code_type(X,digit)},!,late_error.
late_error --> [].
law(phrase(late_error,[49,z(a)],_),no,raises(type_error(character,z(a)))).
twice --> [97,98],!,twice.
twice --> [].
law(phrase(twice,[97,98,97,99],R),R,[[97,99]]).
plain([C|T],R) :- nonvar(C),code_type(C,digit),!,plain(T,R).
plain(S,S).
law(plain([49,50,55,90],R),R,[[90]]).
alias([97|T],T) :- !, alias(T,T).
alias(S,S).
law(alias([97,98,90],R),R,[[98,90]]).

% A new clause changes the alphabet. A prepared caller must forget
% both the positive and the negative decision made from the old head.
letter_a --> [97].
prefix_a --> letter_a,!,prefix_a.
prefix_a --> [].
law((phrase(prefix_a,[97,98,99],First), abolish(letter_a/2),
     assertz((letter_a([98|Z],Z))), phrase(prefix_a,[97,98,99],Second),
     phrase(prefix_a,[98,97],Third)),First-Second-Third,[[98,99]-[97,98,99]-[97]]).

:- initialization((check_laws(grammar_scans),halt)).
