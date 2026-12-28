% The prompt: queries that are typed, their answers and what is said with them.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(occurs)).
:- discontiguous law/3.
:- multifile user:message_hook/3, user:expand_query/4, user:expand_answer/2.
:- dynamic user:message_hook/3, user:expand_query/4, user:expand_answer/2.
:- dynamic([said/1, on/0]).
% An error is a message here, not a case for the debugger.
:- set_prolog_flag(debug_on_error, false).
:- set_prolog_flag(backtrace, false).

user:message_hook(Term, Kind, _) :-
    on, Kind \== silent, Kind \== banner,
    (   Term == query(eof) -> true
    ;   Kind == query -> short(Term, Said), assertz(said(Said))
    ;   assertz(said(Kind-Term))
    ).
short(query(yes(Bindings, true, []-[])), yes(Shown)) :- !, maplist(shown, Bindings, Shown).
short(query(yes(Bindings, true, Left)), yes(Shown, Left)) :- !, maplist(shown, Bindings, Shown).
short(query(more(Bindings, true, []-[])), more(Shown)) :- !, maplist(shown, Bindings, Shown).
short(query(more(Bindings, true, Left)), more(Shown, Left)) :- !, maplist(shown, Bindings, Shown).
short(query(Said), Said) :- !.
short(if_tty([ansi(_, '~w', [Text])]), echo(Text)) :- !.
short(if_tty([Text-[]]), echo(Text)) :- !.
short(Said, Said).
shown(binding([Name], Value, []), Name=Value) :- !.
shown(binding(Names, Value, []), Names=Value) :- !.
shown(Binding, Binding).

% What is said while Text is typed at the prompt that Goal starts.
session(Text, Said) :- session(prolog, Text, Said).
session(Goal, Text, Said) :-
    setup_call_cleanup(
        ( open_string(Text, S), stream_property(Old, alias(user_input)),
          set_stream(S, alias(user_input)), assertz(on) ),
        ( catch(Goal, Ball, assertz(said(ball(Ball)))) -> true ; assertz(said(failed)) ),
        ( retractall(on), set_stream(Old, alias(user_input)), close(S) )),
    findall(X, retract(said(X)), Said).
% A query with one line of keys for each answer.
answers(Query, Said) :- answers(Query, "\n", Said).
answers(Query, Keys, Said) :- string_concat(Query, Keys, Text), session(Text, Said).
with_flag(Flag, Value, Goal) :-
    current_prolog_flag(Flag, Old),
    setup_call_cleanup(set_prolog_flag(Flag, Value), once(Goal), set_prolog_flag(Flag, Old)).

p(1). p(2). p(3).

% Where a query ends, and what stands behind it on its line.
law(session("X = 1. Y = 2.\n", S), S, [[yes(['X'=1]), yes(['Y'=2])]]).
% Bindings, conditional support and attributed variables are independent
% observations. A retry or a new question starts with its own premise list.
law(session("undefined. true.\n", S), S, [[yes([],undefined,[]-[]), yes([])]]).
law(session("X = 1, undefined.\n", S), S, [[yes([binding(['X'],1,[])],undefined,[]-[])]]).
law(session("undefined ; true.\n;\n", S), S, [[more([],undefined,[]-[]),echo(;),yes([])]]).
law(session("dif(X,ban), undefined.\n", S), S, [[yes([],undefined,[dif('$VAR'('X'),ban)]-[])]]).
law(with_flag(prompt_alternatives_on, groundness, session("undefined.\n", S)),
    S, [[yes(undefined,[]-[])]]).
law(session("X = 1.% foo\nY = 2.\n", S), S, [[yes(['X'=1]), yes(['Y'=2])]]).
law((session("X = 1.Y = 2.\nZ = 3.\n", S), S = [error-error(E, _)|L]), E-L, [syntax_error(operator_clash)-[yes(['Z'=3])]]).
law(session("X = 'a. b'.\nX = \"a. b\".\nX = 0'a. Y = 0'. . Z = 0'''.\n", S), S, [[yes(['X'='a. b']), yes(['X'="a. b"]), yes(['X'=97]), yes(['Y'=46]), yes(['Z'=39])]]).
law(session("X = a % c. d\n  .\nX = a /* . */ .\n", S), S, [[yes(['X'=a]), yes(['X'=a])]]).
law(session("% only\n/* this */\n\n", S), S, [[]]).
law(session("X = f(\n  a).\n", S), S, [[yes(['X'=f(a)])]]).
law(session("X = 1", [error-error(E, _)]), E, [syntax_error(end_of_file)]).
law((session("foo(.\nX = 1.\n", S), last(S, L)), L, [yes(['X'=1])]).
% An end stands behind the last character of the text, a line that is not the
% first line of the term begins with the column 0.
place(Text, Error-Line/Column/Count) :-
    session(Text, Said), last(Said, error-error(syntax_error(Error), stream(user_input, Line, Column, Count))).
law((member(T, ["X = 1", "X = 1\n", "X = 1\n\n", "X = 1\n\n\n", "foo(\n", "  X = 1  ", "\n\n  X = 1", "X =\n  1\n", "X = % c\n1 % d", "X /* c\n */", "X\n\tY",
                "true.\n\nX", "true. X", "true. % c\n X\n"]), place(T, P)), P,
    [end_of_file-1/5/4, end_of_file-1/6/5, end_of_file-2/0/6, end_of_file-3/0/7, end_of_file-1/5/4, end_of_file-1/9/8, end_of_file-3/7/8, end_of_file-2/3/7,
     end_of_file-2/4/12, end_of_file-2/2/9, end_of_file-2/1/3, end_of_file-3/1/7, end_of_file-1/7/6, end_of_file-2/3/12]).
law((member(T, [".", "  .\n", "\n .", "true. .\n", "true.\n.\n"]), place(T, P)), P,
    [end_of_clause-1/1/0, end_of_clause-1/3/2, end_of_clause-2/2/2, end_of_clause-1/7/6, end_of_clause-2/1/6]).
law((session("X = a b.\nX = 1.\n", S), S = [error-error(E, _)|L]), E-L, [syntax_error(operator_expected)-[yes(['X'=1])]]).
law((session("X.\nY = 1.\n", S), S = [error-error(E, _)|L]), E-L, [instantiation_error-[yes(['Y'=1])]]).
law((session("1.\n", [error-E]), sub_term(Type, E), Type = type_error(_, _)), Type, [type_error(callable, 1), type_error(_, _)]).
law(session("end_of_file. X = 1.\n", S), S, [[]]).

% Names of the same value come together; the last one says what a variable is.
law(answers("true.\n", S), S, [[yes([])]]).
law(answers("fail.\n", S), S, [[no]]).
law(answers("X = 1, Y = 1, Z = 2.\n", S), S, [[yes([['X', 'Y']=1, 'Z'=2])]]).
law(answers("X = Y.\n", S), S, [[yes(['X'='$VAR'('Y')])]]).
law(answers("X = Y, Y = Z, A = f(X).\n", S), S, [[yes([['X', 'Y']='$VAR'('Z'), 'A'=f('$VAR'('Z'))])]]).
law(answers("X = f(_), Y = g(A, B, A, _C).\n", S), S, [[yes(['X'=f('$VAR'('_')), 'Y'=g('$VAR'('A'), '$VAR'('B'), '$VAR'('A'), '$VAR'('_C'))])]]).
law(answers("length(L, 3), L = [X|_].\n", S), S, [[yes(['L'=['$VAR'('X'), '$VAR'('_'), '$VAR'('_')]])]]).
law(answers("copy_term(f(A, B, A, _), X).\n", S), S, [[yes(['X'=f('$VAR'('_A'), '$VAR'('_'), '$VAR'('_A'), '$VAR'('_'))])]]).
law(answers("_X = 1, _ = 2, Y = 3.\n", S), S, [[yes(['Y'=3])]]).
law(with_flag(toplevel_print_anon, true, answers("_X = 1, _ = 2.\n", S)), S, [[yes(['_X'=1])]]).
law(with_flag(toplevel_name_variables, false, ( answers("X = f(_, _).\n", S), S = [yes([N=f(A, B)])] )), f(N, A, B), [f('X', _, _)]).
law(answers("X = \"s\", Y = 'A b', Z = {a}, W = -(1).\n", S), S, [[yes(['X'="s", 'Y'='A b', 'Z'={a}, 'W'= - 1])]]).

% Values that contain themselves, and those that share a part.
law(answers("X = f(X).\n", S), S, [[yes(['X'=f('$VAR'('X'))])]]).
law(answers("X = f(X, Y, X).\n", S), S, [[yes(['X'=f('$VAR'('X'), '$VAR'('Y'), '$VAR'('X'))])]]).
law(answers("X = [a|X], Y = X.\n", S), S, [[yes([['X', 'Y']=[a|'$VAR'('Y')]])]]).
law(answers("A = f(B), B = g(A).\n", S), S, [[yes(['A'=f(g('$VAR'('A'))), 'B'=g('$VAR'('A'))])]]).
law(answers("X = f(Y, Y), Y = g(1).\n", S), S, [[yes(['X'=f(g(1), g(1)), 'Y'=g(1)])]]).
law(with_flag(toplevel_print_factorized, true, answers("X = f(Y, Y), Y = g(1).\n", S)), S, [[yes([binding(['X'], f('$VAR'('_S1'), '$VAR'('_S1')), ['$VAR'('_S1')=g(1)]), 'Y'=g(1)])]]).
law(with_flag(toplevel_print_factorized, true, answers("A = g(1), X = f(A, h(B, B)), B = s(t).\n", S)), S, [[yes(['A'=g(1), binding(['X'], f(g(1), h('$VAR'('_S1'), '$VAR'('_S1'))), ['$VAR'('_S1')=s(t)]), 'B'=s(t)])]]).

% The keys while there may be more answers.
law(session("p(X).\n;\n;\nY = 1.\n", S), S, [[more(['X'=1]), echo(;), more(['X'=2]), echo(;), yes(['X'=3]), yes(['Y'=1])]]).
law(session("p(X).\n\nY = 1.\n", S), S, [[more(['X'=1]), echo('.'), done, yes(['Y'=1])]]).
law(session("p(X).\n;\n.\nY = 1.\n", S), S, [[more(['X'=1]), echo(;), more(['X'=2]), echo('.'), done, yes(['Y'=1])]]).
law(session("p(X), X >= 3.\nY = 1.\n", S), S, [[yes(['X'=3]), yes(['Y'=1])]]).
law(session("p(X), !.\nY = 1.\n", S), S, [[yes(['X'=1]), yes(['Y'=1])]]).
law(session("member(X, [a, b]).\n;\n", S), S, [[more(['X'=a]), echo(;), yes(['X'=b])]]).
law(session("p(X).\nn\nr\nY = 1.\n", S), S, [[more(['X'=1]), echo(;), more(['X'=2]), echo(;), yes(['X'=3]), yes(['Y'=1])]]).
law(session("p(X).\n?\nc\n", S), S, [[more(['X'=1]), help-query(help), action, echo('.'), done]]).
law(session("p(X).\ne\na\n", S), S, [[more(['X'=1]), no_action(101), action, echo('.'), done]]).
law(session("true ; true.\n;\n", S), S, [[more([]), echo(;), yes([])]]).
law(session("(p(X) ; throw(x)), X > 3.\n", S), S, [[error-unhandled_exception(x)]]).
law(session("p(X), Y = f(X).\nb\nZ = 1.\nend_of_file.\n;\n.\n", S), S, [[more(['X'=1, 'Y'=f(1)]), informational-break(begin, 1), yes(['Z'=1]), informational-break(end, 1), more(['X'=1, 'Y'=f(1)]), echo('.'), done, error-dwim_undefined(user:(;), [system:(_;_)]), no]]).
law(with_flag(answer_write_options, [max_depth(3)], ( session("p(X).\n+\n-\n-\nw\np\n\n", _), current_prolog_flag(answer_write_options, O) )), O, [[portrayed(true), max_depth(1)]]).
law(with_flag(answer_write_options, [quoted(true)], ( session("p(X).\n+\n\n", _), current_prolog_flag(answer_write_options, A), session("p(X).\n-\n\n", _), current_prolog_flag(answer_write_options, B) )), A-B, [[quoted(true)]-[max_depth(10), quoted(true)]]).

% When it waits for a key.
law(with_flag(prompt_alternatives_on, groundness, answers("p(X).\n", "\n", S)), S, [[more(['X'=1]), echo('.'), done]]).
law(with_flag(prompt_alternatives_on, groundness, answers("true.\n", "", S)), S, [[yes(true, []-[])]]).
law(with_flag(prompt_alternatives_on, groundness, answers("X = Y.\n", "\n", S)), S, [[more(['X'='$VAR'('Y')]), echo('.'), done]]).
law(with_flag(prompt_alternatives_on, groundness, answers("p(_).\n", "Y = 1.\n\n", S)), S, [[yes(true, []-[]), more(['Y'=1]), echo('.'), done]]).
law(with_flag(prompt_alternatives_on, all, answers("true.\n", ";\n", S)), S, [[more([]), echo(;), no]]).
law(with_flag(prompt_alternatives_on, all, answers("X = 1.\n", "\n", S)), S, [[more(['X'=1]), echo('.'), done]]).

% Errors, abort/0 and the end.
law(session("throw(x).\nY = 1.\n", S), S, [[error-unhandled_exception(x), yes(['Y'=1])]]).
law(session("X = 1, abort.\nY = 1.\n", S), S, [[informational-unwind(abort), yes(['Y'=1])]]).
law(session("p(X), X > 1, throw(f(X)).\n", S), S, [[error-unhandled_exception(f(2))]]).
law((session("atom_length(X, Y).\n", S), S = [error-unhandled_exception(E)|_]), E, [error(instantiation_error, context(system:atom_length/2, _))]).
law(session("throw(_).\nY = 1.\n", S), S, [[error-unhandled_exception(error(instantiation_error, context(system:throw/1, _))), yes(['Y'=1])]]).
law(session("X = 1.\nend_of_file.\nY = 2.\n", S), S, [[yes(['X'=1])]]).
law((session("abort", S), nonvar(S)), x, [x]).

% A prompt within a prompt.
levels(L) :- ( current_prolog_flag(break_level, N) -> true ; N = none ), assertz(said(L-N)).
law((levels(a), retract(said(X))), X, [a-none]).
law(session("levels(a).\n", S), S, [[a-0, yes([])]]).
law(session("levels(a).\nbreak.\nlevels(b).\nbreak.\nlevels(c).\nend_of_file.\nlevels(d).\nend_of_file.\nlevels(e).\n", S), S, [[a-0, yes([]), informational-break(begin, 1), b-1, yes([]), informational-break(begin, 2), c-2, yes([]), informational-break(end, 2), yes([]), d-1, yes([]), informational-break(end, 1), yes([]), e-0, yes([])]]).
law(session("break.\nabort.\nlevels(b).\n", S), S, [[informational-break(begin, 1), informational-unwind(abort), b-1, yes([]), informational-break(end, 1), yes([])]]).
law(session(break, "levels(a).\n", S), S, [[a-0, yes([])]]).

% halt/1 ends the program, unless a goal of at_halt/1 cancels it: then the prompt fails
% where it was called, and the one around it goes on.
staying(Goal) :- at_halt(( on -> cancel_halt(because) ; true )), Goal.
law(staying(session("X = 1.\nhalt(3).\nX = 2.\n", S)), S, [[yes(['X'=1]), informational-cancel_halt(because), failed]]).
law(staying(session("break.\nX = 1.\nhalt(3).\nlevels(a).\n", S)), S, [[informational-break(begin, 1), yes(['X'=1]), informational-cancel_halt(because), no, a-0, yes([])]]).
law(staying(session("break.\nbreak.\nhalt.\nlevels(b).\nhalt.\nlevels(a).\n", S)), S, [[informational-break(begin, 1), informational-break(begin, 2), informational-cancel_halt(because), no, b-1, yes([]), informational-cancel_halt(because), no, a-0, yes([])]]).
law(staying(session("( break ; X = 1 ).\nhalt(3).\nX = 2.\n", S)), S, [[informational-break(begin, 1), informational-cancel_halt(because), yes(['X'=1]), yes(['X'=2])]]).
law(staying(session("catch(halt(3), E, assertz(said(E))).\nX = 2.\n", S)), S, [[unwind(halt(3)), informational-cancel_halt(because), failed]]).
law(staying(session("catch(( break ; true ), E, assertz(said(E))).\nhalt(3).\nX = 2.\n", S)), S, [[informational-break(begin, 1), informational-cancel_halt(because), yes([]), yes(['X'=2])]]).
law(staying(session("with_output_to(string(S), ( write(a), ( break ; write(b) ) )).\nset_output(user_error), halt(3).\n", S)), S, [[informational-break(begin, 1), informational-cancel_halt(because), yes(['S'="ab"])]]).
law(session("X = 1, prolog, Y = 2.\nlevels(a).\n", S), S, [[informational-break(begin, 1), a-1, yes([]), informational-break(end, 1), yes(['X'=1, 'Y'=2])]]).
law((session("X = 1.\n", _), levels(a), retract(said(X))), X, [a-none]).
law(session(( prolog ; true ), "Y = 1.\n", S), S, [[yes(['Y'=1])]]).

% The current streams are those of the user, until a query sets others.
into(Goal, Text) :- with_output_to(string(Text), Goal).
law((into(session("current_output(O), stream_property(U, alias(user_output)), ( O == U -> X = same ; X = other ), O = _, U = _.\n", S), _), S = [yes(L)], last(L, Last)), Last, ['X'=same]).
law(session("read(X).\nfoo.\nX = 1.\n", S), S, [[yes(['X'=foo]), yes(['X'=1])]]).
law(session("with_output_to(string(S), ( write(a), break, write(b) )).\nX = 1.\nend_of_file.\n", S), S, [[informational-break(begin, 1), yes(['X'=1]), informational-break(end, 1), yes(['S'="ab"])]]).

% What a query leaves: side effects, and bindings only in the mode recursive.
law(session("nb_setval(prompt_test, 1).\nnb_getval(prompt_test, X).\n", S), S, [[yes([]), yes(['X'=1])]]).
law(session("b_setval(prompt_test, 2).\nnb_getval(prompt_test, X).\n", S), S, [[yes([]), yes(['X'=1])]]).
law(with_flag(toplevel_mode, recursive, session("b_setval(prompt_test, 2).\nnb_getval(prompt_test, X).\nfail.\nnb_getval(prompt_test, X).\n", S)), S, [[yes([]), yes(['X'=2]), no, yes(['X'=2])]]).
law(nb_getval(prompt_test, X), X, [1]).

% $X is the last value of X.
law(session("X = 1, Y = f(_).\nZ = $X.\nZ = $Y.\nX = 2.\nZ = $X.\n", S), S, [[yes(['X'=1, 'Y'=f('$VAR'('_'))]), yes([['Z', 'X']=1]), yes([['Z', 'Y']=f('$VAR'('_'))]), yes(['X'=2]), yes([['Z', 'X']=2])]]).
law(session("X = f(X).\nY = g($X).\n", S), S, [[yes(['X'=f('$VAR'('X'))]), yes([binding(['Y'], g('$VAR'('_S1')), ['$VAR'('_S1')=f('$VAR'('_S1'))]), 'X'=f('$VAR'('_S1'))])]]).
law(session("X = 1.\nX = a, Z = $X.\n", S), S, [[yes(['X'=1]), yes(['X'=a, ['Z', 'X']=1])]]).
law(session("X = 1.\nfail.\nX = X.\nZ = $X.\n", S), S, [[yes(['X'=1]), no, yes([]), yes([['Z', 'X']=1])]]).
law((session("Z = $Nosuch, X = 1.\nX = 2.\n", S), S = [error-error(E, _)|L]), E-L, [existence_error(answer_variable, 'Nosuch')-[yes(['X'=2])]]).
law(session("X = $ .\nZ = $a.\n", S), S, [[yes(['X'=($)]), yes(['Z'= $a])]]).
law((with_flag(toplevel_var_size, 5, ( session("Big = 1.\n", _), session("Big = f(1,2,3,4,5,6,7,8).\nX = $Big.\n", S) )), S = [_, error-error(E, _)]), E, [existence_error(answer_variable, 'Big')]).
law((session("X1 = 1, X2 = b.\n", _), with_output_to(string(T), \+ print_toplevel_variables), sub_string(T, 0, 28, _, F)), F, ["$X2 =       b\n$X1 =       1\n"]).
law(verbose_expansion(X), X, [on]).
law(verbose_expansion(off), x, [x]).
law(verbose_expansion(foo), x, []).

% Goals that change queries and answers.
expanding(Clause, Goal) :- setup_call_cleanup(assertz(Clause, Ref), once(Goal), erase(Ref)).
law(expanding((user:expand_query(foo(X), p(X), N, N)), answers("foo(X).\n", S)), S, [[more(['X'=1]), echo('.'), done]]).
law(expanding((user:expand_query(foo, (Z = 1), N, ['Z'=Z|N])), answers("foo.\n", S)), S, [[yes(['Z'=1])]]).
law(expanding((user:expand_answer(_, ['A'=1])), answers("X = 2.\n", S)), S, [[yes(['A'=1])]]).
law(expanding((user:expand_answer(N, N1) :- append(N, ['New'=x], N1)), session("X = 2.\nY = $New.\n", S)), S, [[yes(['X'=2, 'New'=x]), yes([['Y', 'New', 'New']=x])]]).
law(expanding((user:expand_query(foo, _, _, _) :- throw(x)), session("foo.\nX = 1.\n", S)), S, [[error-x, yes(['X'=1])]]).
gp(0).
law(expanding((user:goal_expansion(gp(X), p(X))), answers("gp(X), X > 2.\n", S)), S, [[yes(['X'=3])]]).

% Goals that are left.
law(answers("freeze(X, true).\n", S), S, [[yes([], [freeze('$VAR'('X'), true)]-[])]]).
law(answers("freeze(X, p(Y)), X = Z.\n", S), S, [[yes(['X'='$VAR'('Z')], [freeze('$VAR'('Z'), p('$VAR'('Y')))]-[])]]).
law(answers("dif(X, Y), Z = f(X).\n", S), S, [[yes(['Z'=f('$VAR'('X'))], [dif('$VAR'('Y'), '$VAR'('X'))]-[])]]).
law(answers("freeze(X, true), Y = 1.\n", S), S, [[yes(['Y'=1], [freeze('$VAR'('X'), true)]-[])]]).
law(answers("when(ground(f(X, Y)), p(X)).\n", S), S, [[yes([], [when(ground(f('$VAR'('X'), '$VAR'('Y'))), p('$VAR'('X')))]-[])]]).
law(answers("put_attr(X, prompt_test, 1).\n", S), S, [[yes([], [put_attr('$VAR'('X'), prompt_test, 1)]-[])]]).
law(answers("freeze(_, true).\n", S), S, [[yes([])]]).
law(with_flag(toplevel_residue_vars, true, answers("freeze(_, true).\n", S)), S, [[yes([], []-[freeze('$VAR'('_'), true)])]]).
law(with_flag(toplevel_residue_vars, true, answers("freeze(X, true), freeze(_, p(Y)), Y = 1.\n", S)), S, [[yes(['Y'=1], [freeze('$VAR'('X'), true)]-[freeze('$VAR'('_'), p(1))])]]).
:- dynamic added/1.
added --> { added(X) }, !, [X].
:- residual_goals(added).
added_goal(Goal, Session) :- setup_call_cleanup(assertz(added(Goal)), once(Session), retractall(added(_))).
law(added_goal(more(goal), answers("X = 1.\n", S)), S, [[yes(['X'=1], [more(goal)]-[])]]).
law(added_goal(more(goal), answers("freeze(X, true).\n", S)), S, [[yes([], [more(goal), freeze('$VAR'('X'), true)]-[])]]).
law(residual_goals(added), x, raises(context_error(nodirective, residual_goals(user:added)))).
law(residual_goals(m:added), x, raises(context_error(nodirective, residual_goals(m:added)))).

% Qualified clients can use the same presentation without starting a prompt.
law(prolog:translate_bindings(['A'=1,'B'=1,'C'=3,'D'=1], B, [], [], R),
    B-R, [[binding(['A','B','D'],1,[]),binding(['C'],3,[])]-([]-[])]).
law(prolog:translate_bindings(['X'=X,'Y'=X], B, [], [], R),
    B-R, [[binding(['X'],'$VAR'('Y'),[])]-([]-[])]).
law(( X=f(X), prolog:translate_bindings(['X'=X], B, [], [], _) ),
    B, [[binding(['X'],f('$VAR'('X')),[])]]).
law(( freeze(X,true), freeze(Y,true),
      prolog:translate_bindings(['X'=X], B, [Y], [yard:g(X)], yard:R) ),
    B-R, [[]-([g('$VAR'('X')),freeze('$VAR'('X'),true)]-[freeze('$VAR'('_'),true)])]).
law(( freeze(X,write(x)), freeze(Y,write(y)),
      with_output_to(string(T),prolog:translate_bindings([],_,[X,Y],[foo(Y)],_)) ),
    T, ["yx"]).

% A goal that no program defines may be a mistake in the name of another one.
foobar(1, 2). foobaz(a).
barred(1).
law(session("fobar(X, Y).\ny\n", S), S, [[dwim_correct("foobar(X,Y)"), echo(yes), yes(['X'=1, 'Y'=2])]]).
law((session("fobar(X, Y).\nn\n", S), S = [A|_]), A, [dwim_correct("foobar(X,Y)")]).
law(session("bared(X).\n\n", S), S, [[dwim_correct("barred(X)"), echo(yes), yes(['X'=1])]]).
law((session("fobar(X).\n", S), S = [E|_]), E, [error-dwim_undefined(user:fobar(_), [user:foobar(_, _)])]).
law((session("nothing_like_it(1).\n", S), S = [error-unhandled_exception(error(E, _))|L]), E-L, [existence_error(procedure, nothing_like_it/1)-[]]).
% It is named as the prompt sees it: with a module only if that is not the one
% where queries run. A rule or a directive is no misspelt goal.
:- dynamic([yard:gate/1, field:gate/1]).
missing(Text, PI/Said) :-
    session(Text, All), memberchk(error-unhandled_exception(error(existence_error(procedure, PI), Context)), All),
    ( nonvar(Context), Context = context(toplevel, _) -> Said = misspelt ; Said = no_goal ).
law((member(T, ["nothing_like_it(1).\n", "user:nothing_like_it(1).\n", "yard:nothing_like_it(1).\n", "yard:user:nothing_like_it(1).\n",
                "findall(X, nothing_like_it(X), L).\n", "yard:(true, nothing_like_it(1)).\n", "Y^nothing_like_it(Y).\n"]), missing(T, P)), P,
    [nothing_like_it/1/misspelt, nothing_like_it/1/misspelt, (yard:nothing_like_it/1)/misspelt, nothing_like_it/1/misspelt,
     nothing_like_it/1/misspelt, (yard:nothing_like_it/1)/misspelt, nothing_like_it/1/misspelt]).
law((member(T, ["nothing_like_it(1).\n", "yard:nothing_like_it(1).\n", "user:nothing_like_it(1).\n", "field:nothing_like_it(1).\n"]),
     string_concat("module(yard).\n", T, T1), string_concat(T1, "module(user).\n", T2), missing(T2, P)), P,
    [nothing_like_it/1/misspelt, nothing_like_it/1/misspelt, (user:nothing_like_it/1)/misspelt, (field:nothing_like_it/1)/misspelt]).
law((member(T, ["a :- b.\n", ":- b.\n", "?- b.\n", "a => b.\n", "true, (a :- b).\n", "yard:(a :- b).\n"]), missing(T, P)), P,
    [(:-)/2/no_goal, (:-)/1/no_goal, (?-)/1/no_goal, (=>)/2/misspelt, (:-)/2/no_goal, (yard:(:-)/2)/misspelt]).
law((session("catch(fobar(1, 2), _, fail).\nn\n", S), S = [E|_]), E, [dwim_correct("foobar(1,2)")]).


:- initialization(( check_laws(prompt), halt )).
