% Goals that a format runs, and what they and the hook portray/1 write into the text.
:- use_module(laws).
:- use_module(library(prolog_format)).
:- discontiguous law/3.

p(X) :- write(p(X)).
q(X) :- X = 1, write(q(X)).
:- multifile user:portray/1.
:- dynamic user:portray/1.
user:portray(hidden(X)) :- format("<~w>", [X]).
user:portray(declines(_)) :- write(half), fail.
user:portray(breaks(_)) :- write(half), throw(oops).

text(Format, Args, Text) :- format(string(Text), Format, Args).
% What is written before a goal fails or throws.
before(Goal, Text) :- with_output_to(string(Text), ( catch(Goal, _, true) -> true ; true )).

law(format_spec("α~*W猫~:d~~",Spec),Spec,
    [[text("α"),escape(star,no_colon,'W'),text("猫"),escape(nothing,colon,d),
      escape(nothing,no_colon,~)]]).
law(phrase(format_spec(Spec),[126,96,29483,116,126,45,50,100]),Spec,
    [[escape(character(29483),no_colon,t),escape(number(-2),no_colon,d)]]).
law(format_spec('~+03r~+',Spec),Spec,[[escape(number(3),no_colon,r),escape(nothing,no_colon,+)]]).
law(format_spec('',Spec),Spec,[[]]).
law(format_spec([a,b],Spec),Spec,[[text("ab")]]).
law(format_types("~a~c~d~D~I~r~R~e~E~f~g~G~i~k~p~q~w~W~s~@~t~n~N~|~+~~",T),T,
    [[atom,integer,integer,integer,integer,integer,integer,float,float,float,float,float,
      any,any,any,any,any,any,list,text,callable]]).
law(format_types('~*W~*n~*t~*i',T),T,[[number,any,list,number,number,number,any]]).
law(format_spec("abc~:",_),no,[]).
law(format_spec([126,96],_),no,[]).
law(format_types('~x',_),no,raises(existence_error(format_character,x))).
law(format_spec(unknown(1),_),no,raises(type_error(string,unknown(1)))).
law(format_spec(_,_),no,raises(instantiation_error)).
law(text("a~@b", [p(2)], T), T, ["ap(2)b"]).
law(text("a~@b", p(2), T), T, ["ap(2)b"]).
law(text("~@~@", [p(1), p(2)], T), T, ["p(1)p(2)"]).
law(text("~@~w~@~p", [p(1), x, p(2), hidden(3)], T), T, ["p(1)xp(2)<3>"]).
law(text("~w~t~@~t~20||", [a, p(2)], T), T, ["a       p(2)        |"]).
law(text("abc~@", [format("~t~w~10|", [x])], T), T, ["abc      x"]).
law(text("α~`猫tβ~`😀tγ~10|", [], T), T, ["α猫猫猫β😀😀😀😀γ"]).
law(text("x~`_t~`-t~7+q~t~3+", [], T), T, ["x___---q  "]).
% Overflow keeps the full text. Subsequent fields still begin at
% the requested stop, including an explicit zero. A bare ~| remembers
% the current column instead.
law(text("abcdefghij~8|~`-t~20|x", [], T), T, ["abcdefghij------------x"]).
law(text("abcdefghij~t~8|~t~w~20|x", [q], T), T, ["abcdefghij           qx"]).
law(text("abcdef~2|~4+q~t~9|x", [], T), T, ["abcdef    q  x"]).
law(text("abcdef~0|~N~3|x", [], T), T, ["abcdef   x"]).
law(text("abcdef~|~8|x", [], T), T, ["abcdef  x"]).
law(text("abcdef~2|~N~4+x", [], T), T, ["abcdef\n    x"]).
law(text("~8|~2|~`Xt~7|Y", [], T), T, ["        XXXXXY"]).
law(text("abcdef~2|~`猫tα~`-t~8|Z", [], T), T, ["abcdef猫猫α---Z"]).
law(with_output_to(string(T), (format("abcdef~2|"),format("~8|x"))), T, ["abcdef  x"]).
law((text("a~3c~3s~2n", [0, "x"], T), string_codes(T, Codes)), Codes,
    [[97,0,0,0,120,32,32,10,10]]).
law((text("a~0t~4|b", [], T), string_codes(T, Codes)), Codes, [[97,0,0,0,98]]).
law(text("~1000001c", [97], _), x, raises(format('repeat count too large'))).
law(text("~1000001n", [], _), x, raises(format('repeat count too large'))).
law(text("~1000001s", ["hi"], _), x, raises(format('column too large'))).
law(text("~3|~999998+", [], _), x, raises(format('column too large'))).
law(text("~1000001d", [bad], _), x, raises(format('precision too large'))).
law(text("~1000001g", [1.0], _), x, raises(format('precision too large'))).
law(text("~@", [(member(X, [1, 2, 3]), X > 1, write(X))], T), T, ["2"]).
law(text("~@", [(true, !, write(x) ; write(y))], T), T, ["x"]).
law(text("~@", [lists:(append(_, [X], [1, 2]), write(X))], T), T, ["2"]).
law((text("~@", [q(X)], _), var(X)), x, [x]).

% The text that a goal has written stays when it fails or throws.
law(text("a~@b", [fail], T), T, []).
law(text("a~@b", [throw(y)], T), T, throws(y)).
law(before(format("a~@b", [(write(x), fail)]), T), T, ["ax"]).
law(before(format("a~@b", [(write(x), throw(y))]), T), T, ["ax"]).
law(before(format("~@", [p(1), 2]), T), T, ["p(1)"]).
law(text("~@", [p(1), 2], T), T, raises(format('too many arguments'))).
law(text("~@~w", [p(1)], T), T, raises(format('not enough arguments'))).
law(text("~@", [], T), T, raises(format('not enough arguments'))).

% The error names the goal.
law(text("~@", _, T), T, raises(instantiation_error)).
law(text("~@", [_], T), T, raises(instantiation_error)).
law(text("~@", [1], T), T, raises(type_error(callable, 1))).
law(text("~@", ["write(a)"], T), T, raises(type_error(callable, "write(a)"))).
law(text("~@", [user:1], T), T, raises(type_error(callable, 1))).

% portray/1 writes a subterm, declines it, or breaks off.
law(text("~p", [f(hidden(1), [hidden(2)])], T), T, ["f(<1>,[<2>])"]).
law(text("a~pb~t~20|c", [hidden(1)], T), T, ["a<1>b               c"]).
law(text("~p", [f(declines(1))], T), T, ["f(half declines(1))"]).
law(text("~W", [hidden(1), [portray(true)]], T), T, ["<1>"]).
law(text("~W", [hidden(1), []], T), T, ["hidden(1)"]).
law(text("~p", [breaks(1)], T), T, throws(oops)).
law(before(format("a~p", [breaks(1)]), T), T, ["ahalf"]).
law(before(print(breaks(1)), T), T, ["half"]).
law(before(print([hidden(1), breaks(1), hidden(2)]), T), T, ["[<1>,half"]).
law(before(write_term('A b'(x, breaks(1)), [portray(true), quoted(true)]), T), T, ["'A b'(x,half"]).
law(before(write_term(f(x, y), [portray_goal([X, _]>>( X == y, write(ex), throw(a) ))]), T), T, ["f(x,ex"]).

:- initialization(( check_laws(goals_in_formats), halt )).
