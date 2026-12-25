% How the answers of the prompt are written.
:- use_module(laws).
:- use_module(library(readutil)).
:- discontiguous law/3.

:- set_prolog_flag(debug_on_error, false).
:- set_prolog_flag(backtrace, false).

% What is written while Text is typed at the prompt.
written(Text, Written) :-
    tmp_file(prompt, File),
    setup_call_cleanup(
        ( open_string(Text, In), open(File, write, Out, [encoding(utf8)]),
          stream_property(In0, alias(user_input)), stream_property(Out0, alias(user_output)),
          stream_property(Error0, alias(user_error)),
          set_stream(In, alias(user_input)), set_stream(Out, alias(user_output)),
          set_stream(Out, alias(user_error)) ),
        prolog,
        ( set_stream(Out0, alias(user_output)), set_stream(Error0, alias(user_error)),
          set_stream(In0, alias(user_input)), close(In), close(Out) )),
    read_file_to_string(File, Written, [encoding(utf8)]),
    delete_file(File).
% The text of one answer without the empty lines at its end.
answer(Query, Answer) :- answer(Query, "\n", Answer).
answer(Query, Keys, Answer) :-
    string_concat(Query, Keys, Text), written(Text, Written), split_string(Written, "", "\n", [Answer]).
with_flag(Flag, Value, Goal) :-
    current_prolog_flag(Flag, Old),
    setup_call_cleanup(set_prolog_flag(Flag, Value), once(Goal), set_prolog_flag(Flag, Old)).

p(1). p(2). p(3).

law(written("true.\nfail.\nX = 1.\n", W), W, ["true.\n\nfalse.\n\nX = 1.\n\n\n"]).
law(with_flag(toplevel_extra_white_line, false, written("true.\nfail.\nX = 1.\n", W)), W, ["true.\nfalse.\nX = 1.\n\n"]).
law(written("p(X).\n;\n;\nX = 1.\n", W), W, ["X = 1 \nX = 2 \nX = 3.\n\nX = 1.\n\n\n"]).
law(written("p(X).\n\n", W), W, ["X = 1 \n\n\n"]).
law(written("write(a).\nwrite(a), nl.\nwrite(a), p(X).\n\n", W), W, ["a\ntrue.\n\na\ntrue.\n\na\nX = 1 \n\n\n"]).

% The end of an answer never joins the last symbol.
law(answer("X = 1, Y = 2.\n", A), A, ["X = 1,\nY = 2."]).
law(answer("X = a+ + .\n", A), A, ["X = a+(+)."]).
law(answer("X = (+), Y = '.' .\n", A), A, ["X = (+),\nY = ('.')."]).
law(answer("X = \"a.\", Y = 'a.'.\n", A), A, ["X = \"a.\",\nY = 'a.'."]).
law(answer("X = [], Y = {}, Z = '[]'.\n", A), A, ["X = [],\nY = {},\nZ = '[]'."]).
law(answer("X = 0'a, Y = 1.0, Z = -1, W = - 1, V = 1-2, U = 1 - -2.\n", A), A, ["X = 97,\nY = 1.0,\nZ = -1,\nW = - 1,\nV = 1-2,\nU = 1- -2."]).

% Terms: quotes, operators, blanks after commas, and how deep it goes.
law(answer("X = 'A b', Y = f('C', d), Z = 'don''t'.\n", A), A, ["X = 'A b',\nY = f('C', d),\nZ = 'don\\'t'."]).
law(answer("X = f(a,b,(c,d),(e:-f)), Y = (a:-b,c;d->e).\n", A), A, ["X = f(a, b, (c, d), (e:-f)),\nY = (a:-b, c;d->e)."]).
law(answer("X = [a,b|C], Y = [(a,b),(c:-d)], Z = [-], W = - - a.\n", A), A, ["X = [a, b|C],\nY = [(a, b), (c:-d)],\nZ = [-],\nW = - -a."]).
law(answer("X = [(:- a)], Y = (\\+a), Z = (a=b), W = a:b:c.\n", A), A, ["X = [(:-a)],\nY = (\\+a),\nZ = (a=b),\nW = a:b:c."]).
law(answer("numlist(1, 20, L).\n", A), A, ["L = [1, 2, 3, 4, 5, 6, 7, 8, 9|…]."]).
law(answer("X = f(f(f(f(f(f(f(f(f(f(f(f(a)))))))))))).\n", A), A, ["X = f(f(f(f(f(f(f(f(f(f(…))))))))))."]).
law(answer("X = \"a\\nb\\\\\", Y = 'a\\nb', Z = `ab`.\n", A), A, ["X = \"a\\nb\\\\\",\nY = 'a\\nb',\nZ = [97, 98]."]).
law(answer("X = \"č€\", Y = 'Ž', Z = ž.\n", A), A, ["X = \"č€\",\nY = 'Ž',\nZ = ž."]).
law(answer("X = '$VAR'(1), Y = '$VAR'('Foo'), Z = '$VAR'(x).\n", A), A, ["X = B,\nY = Foo,\nZ = '$VAR'(x)."]).
portray(secret(_)) :- write('<...>').
law(answer("X = f(secret(1)).\n", A), A, ["X = f(<...>)."]).
law(with_flag(answer_write_options, [quoted(false), max_depth(3)], answer("X = 'A b', Y = [1,2,3,4,5].\n", A)), A, ["X = A b,\nY = [1,2|…]."]).

% Names, equations and goals that are left.
law(answer("X = Y, Z = X.\n", A), A, ["X = Y, Y = Z."]).
law(answer("X = f(_, Y, Y, _).\n", A), A, ["X = f(_, Y, Y, _)."]).
law(answer("length(L, 3), L = [X|_].\n", A), A, ["L = [X, _, _]."]).
law(answer("X = f(X), Y = [X|Y].\n", A), A, ["X = f(X),\nY = [X|Y]."]).
law(answer("X = f(Y, 1), Y = [a|Y].\n", A), A, ["X = f(_S1, 1), % where\n    _S1 = [a|_S1],\nY = [a|_S1]."]).
law(answer("X = [Y, Z], Y = f(Z), Z = g(Y, W).\n", A), A, ["X = [f(_S1), _S1], % where\n    _S1 = g(f(_S1), W),\nY = f(_S1),\nZ = g(f(_S1), W)."]).
law(answer("freeze(X, true), Y = 1.\n", A), A, ["Y = 1,\nfreeze(X, true)."]).
law(answer("freeze(X, (p(Y), p(Z))), freeze(Y, (p(1) -> p(X) ; p(X))).\n", A), A, ["freeze(X, (p(Y), p(Z))),\nfreeze(Y, (p(1)->p(X);p(X)))."]).
% A variable that the query does not name gets a name only if '$VAR'(Name) is
% written as a name.
answer_with(Options, Query, Answer) :- with_flag(answer_write_options, Options, answer(Query, Answer)).
law((member(O, [[quoted(true), portray(true)], [quoted(true), portrayed(true)], [quoted(true), numbervars(true)]]), answer_with(O, "length([X|L], 3), T = f(L, L, X).\n", A)), A,
    ["L = [_A,_B],\nT = f([_A,_B],[_A,_B],X).", "L = [_A,_B],\nT = f([_A,_B],[_A,_B],X).", "L = [_A,_B],\nT = f([_A,_B],[_A,_B],X)."]).
law((member(O, [[], [quoted(true)], [quoted(true), portray(true), numbervars(false)]]), answer_with(O, "X = f(Y, Z, Z).\n", A)), A,
    ["X = f($VAR(Y),$VAR(Z),$VAR(Z)).", "X = f('$VAR'('Y'),'$VAR'('Z'),'$VAR'('Z')).", "X = f('$VAR'('Y'),'$VAR'('Z'),'$VAR'('Z'))."]).
law((member(O, [[quoted(true)], [quoted(true), portray(true)]]), answer_with(O, "X = f(Y, Y), Y = [a|Y].\n", A)), A,
    ["X = f('$VAR'('_S1'),'$VAR'('_S1')), % where\n    _S1 = [a|'$VAR'('_S1')],\nY = [a|'$VAR'('_S1')].", "X = f(_S1,_S1), % where\n    _S1 = [a|_S1],\nY = [a|_S1]."]).
law(( answer_with([quoted(true)], "length(L, 1).\n", A), split_string(A, "_", "0123456789G", Parts) ), Parts, [["L = [", "]."]]).
law(with_flag(toplevel_residue_vars, true, answer("freeze(_, true), X = 1.\n", A)), A, ["X = 1,\n% with pending residual goals\nfreeze(_, true)."]).
law(with_flag(toplevel_print_factorized, true, answer("Y = g(1), X = f(Y, Y).\n", A)), A, ["Y = g(1),\nX = f(_S1, _S1), % where\n    _S1 = g(1)."]).

% Errors and other messages.
law(answer("X = a b.\n", A), A, ["ERROR: Syntax error: Operator expected\nERROR: X = a\nERROR: ** here **\nERROR:  b . "]).
law(answer("foo(.\n", A), A, ["ERROR: Syntax error: Unexpected end of clause\nERROR: foo(\nERROR: ** here **\nERROR:  . "]).
law(answer("throw(x).\n", A), A, ["ERROR: Unhandled exception: Unknown message: x"]).
law(answer("throw(_).\n", A), A, ["ERROR: Unhandled exception: throw/1: Arguments are not sufficiently instantiated"]).
% With the flag debug_on_error an error is shown as itself, any other ball as one
% that nobody caught.
law((member(Q, ["X is foo+1.\n", "throw(error(type_error(integer, a), _)).\n", "throw(x).\n"]), with_flag(debug_on_error, true, answer(Q, A))), A,
    ["ERROR: (is)/2: Arithmetic: `foo/0' is not a function", "ERROR: Type error: `integer' expected, found `a' (an atom)", "ERROR: Unhandled exception: Unknown message: x"]).
law(answer("abort.\n", A), A, [""]).
law(answer("X = $Y.\n", A), A, ["X = Y, Y = g(1)."]).
law(answer("print_message(informational, format(\"hi\", [])).\n", A), A, ["true."]).
law((answer("p(X).\n", "h\n\n", A), sub_string(A, 0, 26, _, F)), F, ["X = 1 \n  Possible actions:"]).
law(answer("p(X).\n", "e\n\n", A), A, ["X = 1 \nUnknown action: e (h for help)\nAction? "]).
law(answer("write(a), write(user_output, b), print(c), nl.\n", A), A, ["abc\ntrue."]).
foobar(1, 2).
law(answer("foobaz(X, Y).\n", "y\n", A), A, ["Correct to: \"foobar(X,Y)\"? \nX = 1,\nY = 2."]).
law(answer("foobar(X).\n", "", A), A, ["ERROR: Unknown procedure: foobar/1\nERROR:     However, there are definitions for:\nERROR:         foobar/2 [user]\nfalse."]).


:- initialization(( check_laws(prompt_text), halt )).
