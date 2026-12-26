:- use_module(laws).
:- use_module(library(macros)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Names for terms, replaced while the text is read. */

#define(width, 100).
#define(calc(Expression), Value) :- Value is Expression.
#define(point(X, Y), p(x-X, y-Y)).
#define(twice(X), X-X).
#define(deep(0), done).
#define(deep(N), #deep(M)) :- N > 0, M is N-1.
#define(rest, [b, c]).
#define(kind(X), Kind) :- ( var(X) -> Kind = open ; atom(X) -> Kind = atom ; Kind = other ).
#define(picky(f(X)), X).
#define(where, Position) :- macro_position(_:_:Position).
#define(rule(N), ( generated(N) :- N > 1 )).
#define(both, [first(#width), second]).

wide(W) :- W < #width.
value(#calc(10*10)).
points([#point(0, 0), #point(0, 5)]).
shared(#twice(_)).
counted(#deep(3)).
nested(#twice(#width)).
list([a|#rest]).
dict(_{w: #width}).
kinds(#kind(_), #kind(a), #kind("a")).
kept(#(X), X, "#width", width).
places(#where, x, #where).
negative(- #width, #width - 1).
#rule(2).
#both.
goal(X) :- ( #width > X -> true ; X = #calc(1+1) ), \+ X = #width.
grammar --> [#width], {atom(#kind(x))}.

/* Two files, of which the second has the macros of the first. */
mc1_text(":- module(mc1, []).\n\c
:- use_module(library(macros)).\n\c
#define(size, 7).\n\c
#define(more, #size+1).\n\c
#define(own(X), X-X).\n").
mc2_text(":- module(mc2, []).\n\c
:- use_module(library(macros)).\n\c
#define(before, 1).\n\c
#import(mc1).\n\c
#define(size, 8).\n\c
f(#before, #size, #more, #own(a)).\n").
put(File, Text) :- setup_call_cleanup(open(File, write, Out), write(Out, Text), close(Out)).
law(( member(G, [value(_), points(_), shared(_), counted(_), nested(_), list(_), dict(_),
     kinds(_, _, _), kept(_, _, _, _), negative(_, _), first(_)]), call(G) ), G,
    [value(100), points([p(x-0, y-0), p(x-0, y-5)]), shared(A-A), counted(done), nested(100-100),
     list([a, b, c]), dict(_{w:100}), kinds(open, atom, other), kept(#B, B, "#width", width),
     negative(- 100, 100-1), first(100)]).
law(( shared(A-B), ( A == B -> R = same ; R = other ) ), R, [same]).
law(( places(A, _, B), D is B-A ), D, [11]).
law(( member(W, [1, 100]), ( wide(W) -> A = yes ; A = no ), ( goal(W) -> B = yes ; B = no ) ), A-B,
    [yes-yes, no-no]).
law(( member(N, [1, 2]), ( catch(generated(N), _, fail) -> R = yes ; R = no ) ), R, [no, yes]).
law(( clause(generated(X), B), copy_term(X-B, C) ), C, [2-(2>1)]).
law(( second, phrase(grammar, L) ), L, [[100]]).

/* The terms that a macro does not fit are errors. None is bound by the attempt. */
law(( member(S, ["#nosuch", "#point(1)", "f(#picky(_))", "[x, #calc(foo)]"]), term_string(T, S),
     catch(expand_term(T, _), error(E, _), true) ), E,
    [existence_error(macro, nosuch), existence_error(macro, point(1)), existence_error(macro, picky(_)),
     type_error(evaluable, foo/0)]).
law(( member(S, ["f(#width)", "f(width)", "#width", "[#width|#rest]", "f(#(_))", "f(#1)",
     "(a :- b, #width)", "{#width}"]), term_string(T, S), expand_term(T, E) ), E,
    [f(100), f(width), 100, [100, b, c], f(#_), f(#1), (a:-b, 100), {100}]).

/* Macros of another file. */
law(( tmp_file(macros, D), make_directory(D), directory_file_path(D, 'mc1.pl', F),
     directory_file_path(D, 'mc2.pl', G), mc1_text(T1), put(F, T1), mc2_text(T2), put(G, T2),
     load_files(mc2:G, []), mc2:f(A, B, C, E) ), [A, B, C, E], [[1, 7, 7+1, a-a]]).
law(( member(M, [size, nosuch, own(z)]),
     ( macros:include_macros(mc1, M, T) -> R = is(T) ; R = no ) ), R, [is(7), no, is(z-z)]).
law(( macro_position(P) ), P, [(-):0:0]).

:- initialization(( check_laws(macro_terms), halt )).
