% Directives of format/2 that a program defines.
:- use_module(laws).
:- discontiguous law/3.

pair(N, X) :- format("<~w:~w>", [N, X]).
only(N) :- write(N).
three(N, X, Y) :- format("{~w,~w,~w}", [N, X, Y]).
column(_) :- current_output(S), line_position(S, P), write(P).
twice(_, X) :- member(Y, [1, 2]), write(X-Y).
fails(_, _) :- write(partial), fail.
throws(_, _) :- write(partial), throw(oops).
inner(_, X) :- format("(~T)~t~w~10|", [X, X]).
:- format_predicate('T', pair(_, _)).
:- format_predicate(0'U, only(_)).
:- format_predicate("V", three(_, _, _)).
:- format_predicate('P', column(_)).
:- format_predicate('M', twice(_, _)).
:- format_predicate('F', fails(_, _)).
:- format_predicate('E', throws(_, _)).
:- format_predicate('J', inner(_, _)).
:- format_predicate(q, pair(_, _)).

text(Format, Args, Text) :- format(string(Text), Format, Args).
% What is written before a format fails or throws.
before(Format, Args, Text) :- with_output_to(string(Text), ( catch(format(Format, Args), _, true) -> true ; true )).

% The first argument is the number of the directive, the others are taken from
% the list.
law(text("a~Tb", [x], T), T, ["a<default:x>b"]).
law(text("a~12Tb", [x], T), T, ["a<12:x>b"]).
law(text("a~-5Tb", [x], T), T, ["a<-5:x>b"]).
law(text("a~*Tb", [7, x], T), T, ["a<7:x>b"]).
law(text("a~`xTb", [x], T), T, ["a<120:x>b"]).
law(text("~T", x, T), T, ["<default:x>"]).
law(text("~U ~5U", [], T), T, ["default 5"]).
law(text("~V.", [x, y], T), T, ["{default,x,y}."]).
law(text("~T~w~T~n", [1, 2, 3], T), T, ["<default:1>2<default:3>\n"]).
law(text("~M", [x], T), T, ["x-1"]).
law(text("~J", [x], T), T, ["(<default:x>)x"]).
law(text(`~T`, [x], T), T, ["<default:x>"]).
law(with_output_to(string(T), format("a~Tb", [x])), T, ["a<default:x>b"]).

% One that exists already is replaced.
law(text("~q ~w", ['A', 'B'], T), T, ["<default:A> B"]).


% Also ~a can be defined anew. What a goal has written is not written by that definition again.
bracketed(_, X) :- format("[~w]", [X]).
law(( format_predicate(a, bracketed(_, _)), text("~T ~a ~a", [x, y, z], T), text("~a~t~20|~@ ~a", [b, write(hi), c], U) ),
    T-U, ["<default:x> [y] [z]"-"[b]                 hi [c]"]).

% The text takes its place in the columns.
law(text("a~t~T~20|b", [x], T), T, ["a        <default:x>b"]).
law(text("~T~t~20|b", [x], T), T, ["<default:x>         b"]).
law(text("~t~T~t~20|b", [x], T), T, ["    <default:x>     b"]).
law(text("~w~10|~T~30|~w", [y, x, z], T), T, ["y         <default:x>         z"]).
law(text("~T~+~T~+~T", [1, 2, 3], T), T, ["<default:1><default:2><default:3>"]).
law(text("abc~P~n~P~5|~P", [], T), T, ["abc3\n0    5"]).

% What was written stays when it fails or throws.
law(text("a~Fb", [x], T), T, []).
law(before("a~Fb", [x], T), T, ["apartial"]).
law(text("a~Eb", [x], T), T, throws(oops)).
law(before("a~Eb", [x], T), T, ["apartial"]).
law(before("a~t~w~E~20|b", [y, x], T), T, ["a"]).
law(text("~T", [], T), T, raises(format('not enough arguments'))).
law(text("~V", [x], T), T, raises(format('not enough arguments'))).
law(text("~U", [x], T), T, raises(format('too many arguments'))).
law(before("a~Vb", [x], T), T, ["a"]).

% Which there are.
law(once(current_format_predicate(_, pair(_, _))), x, [x]).
law(current_format_predicate(_, nosuch(_, _)), x, []).

% Errors.
law(format_predicate(_, pair(_, _)), x, raises(instantiation_error)).
law(format_predicate(ab, pair(_, _)), x, raises(type_error(character, ab))).
law(format_predicate('', pair(_, _)), x, raises(type_error(character, ''))).
law(format_predicate(f(x), pair(_, _)), x, raises(type_error(character, f(x)))).
law(format_predicate(-1, pair(_, _)), x, raises(type_error(character_code, -1))).
law(format_predicate(0x110000, pair(_, _)), x, raises(type_error(character_code, 1114112))).
law(format_predicate('Z', _), x, raises(instantiation_error)).
law(format_predicate('Z', 1), x, raises(type_error(callable, 1))).
law(format_predicate('Z', atom), x, raises(domain_error(format_predicate, atom))).
law(format_predicate('Z', user:_), x, raises(instantiation_error)).


:- initialization(( check_laws(directives), halt )).
