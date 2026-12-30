% What a program notices of a flag that it changes, and that all is as before
% when the flag is changed back.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(debug)).
:- discontiguous law/3.

% Goal while Flag has Value.
under(Flag, Value, Goal) :-
    current_prolog_flag(Flag, Old),
    setup_call_cleanup(set_prolog_flag(Flag, Value), Goal, set_prolog_flag(Flag, Old)).
text(Goal, Text) :- with_output_to(string(Text), Goal).

/* ----- Reading ----- */

read_as(Text, Term/Names) :- term_string(Term, Text, [variable_names(Names)]).

law(under(allow_dot_in_atom, true, read_as("f(a.b, x.y:z)", R)), R, [f('a.b', 'x.y':z)/[]]).
law(under(allow_dot_in_atom, true, read_as("a.B", R)), R, ['a.B'/[]]).
law(under(allow_dot_in_atom, true, read_as("a.b. ", R)), R, ['a.b'/[]]).
law(under(allow_dot_in_atom, true, read_as("a..b", R)), R, raises(syntax_error(operator_expected))).
law((under(allow_dot_in_atom, true, true), read_as("f('a.b')", R)), R, [f('a.b')/[]]).

law(under(allow_variable_name_as_functor, true, read_as("F(x,X)", R)), R, ['F'(x,X)/['X'=X]]).
law(under(allow_variable_name_as_functor, true, read_as("f(_g(x),F)", R)), R, [f('_g'(x),F)/['F'=F]]).
law(under(allow_variable_name_as_functor, true, read_as("F (x)", _)), x, raises(syntax_error(operator_expected))).
law(read_as("F(x)", _), x, raises(syntax_error(operator_expected))).

/* ----- Writing attributes ----- */

shown:attr_portray_hook(Value, _) :- format("<~w>", [Value]).
with_value(X, V) :- put_attr(X, shown, V).
named(Text0, Text) :-
    split_string(Text0, "{", "", [_|Parts]), atomic_list_concat(Parts, '{', Text).

law((with_value(X, 'A b'), under(write_attributes, write, text(writeq(X), S0)), named(S0, S)), S, ['shown:\'A b\'}']).
law((with_value(X, 'A b'), under(write_attributes, portray, text(print(X), S0)), named(S0, S)), S, ['<A b>}']).
law((with_value(X, a), under(write_attributes, ignore, text(write(X), S)), ( sub_string(S, _, _, _, "{") -> R = yes ; R = no )),
    R, [no]).
law((with_value(X, a), text(write_term(X, [attributes(write)]), S0), named(S0, S)), S, ['shown:a}']).
law(under(write_attributes, neither, true), x, raises(domain_error(write_attributes, neither))).

/* ----- Options that an operation does not know ----- */

:- dynamic said/1.
:- multifile user:message_hook/3.
user:message_hook(unknown_option(Kind, Option), warning, _) :- assertz(said(Kind-Option)).
user:message_hook(unknown_in_module_user, warning, _) :- assertz(said(unknown)).
user:message_hook(ambiguous_stream_pair(_), warning, _) :- assertz(said(pair)).
heard(Goal, Said) :- retractall(said(_)), call(Goal), findall(X, retract(said(X)), Said).

law(heard(numbervars(f(_), 0, _, [own(1)]), Said), Said, [[]]).
law(heard(under(unknown_option, warning, numbervars(f(_), 0, _, [own(1), singletons(false), own(2)])), Said), Said,
    [[numbervar_option-own(1), numbervar_option-own(2)]]).
law(under(unknown_option, error, numbervars(f(_), 0, _, [own(1)])), x, raises(domain_error(numbervar_option, own(1)))).
law(under(unknown_option, error, numbervars(f(_), 0, N, [singletons(false)])), N, [1]).
% One predicate reads or writes, and takes the options of what it does.
law(under(unknown_option, error, term_string('a b', S, [quoted(true)])), S, ["'a b'"]).
law(under(unknown_option, error, term_string(_, "a", [quoted(true)])), x, raises(domain_error(read_option, quoted(true)))).
law(heard(under(unknown_option, warning, term_string(T, "a", [quoted(true)])), Said), T-Said,
    [a-[read_option-quoted(true)]]).

/* ----- What a table is that does not say it ----- */

:- set_prolog_flag(table_incremental, true).
:- table by_default/1, not_even/1 as opaque.
by_default(1).
not_even(1).
:- set_prolog_flag(table_incremental, false).
:- set_prolog_flag(table_subsumptive, true).
:- table other_default/1, itself/1 as variant.
other_default(1).
itself(1).
:- set_prolog_flag(table_subsumptive, false).
:- table usual/1.
usual(1).
:- set_prolog_flag(table_monotonic, lazy).
:- table waiting/1 as monotonic.
waiting(1).
:- set_prolog_flag(table_monotonic, eager).
:- table at_once/1 as monotonic.
at_once(1).

is_table(Name, Property) :-
    functor(Head, Name, 1), member(Property, [incremental, opaque, lazy, tabled(subsumptive), tabled(variant)]),
    predicate_property(Head, Property).

law(is_table(by_default, P), P, [incremental, tabled(variant)]).
law(is_table(not_even, P), P, [opaque, tabled(variant)]).
law(is_table(other_default, P), P, [tabled(subsumptive)]).
law(is_table(itself, P), P, [tabled(variant)]).
law(is_table(usual, P), P, [tabled(variant)]).
law(is_table(waiting, P), P, [lazy, tabled(variant)]).
law(is_table(at_once, P), P, [tabled(variant)]).

/* ----- Terms without an order ----- */

crossed(X, Y) :- X = f(Y, a), Y = f(X, b).

refused(Goal) :- catch((Goal, fail), error(_, _), true).

law((crossed(X, Y), under(incomparable, error, refused(compare(_, X, Y)))), x, [x]).
law((crossed(X, Y), under(incomparable, error, refused(X @< Y))), x, [x]).
law((crossed(X, Y), under(incomparable, error, refused(msort([X,Y], _)))), x, [x]).
law((crossed(X, Y), under(incomparable, error, refused(keysort([X-1,Y-2], _)))), x, [x]).
law((crossed(X, Y), under(incomparable, error, X \== Y)), x, [x]).
law((crossed(X, _), under(incomparable, error, msort([X,b,1], [A,B|_]))), A-B, [1-b]).
law((crossed(X, Y), compare(O, X, Y), ( O == (=) -> R = same ; R = differ )), R, [differ]).

/* ----- How large a fraction may become ----- */

bounded(Action, Goal) :-
    setup_call_cleanup(( set_prolog_flag(max_rational_size, 100), set_prolog_flag(max_rational_size_action, Action) ),
                       Goal,
                       ( set_prolog_flag(max_rational_size, infinite), set_prolog_flag(max_rational_size_action, error) )).

law(\+ current_prolog_flag(max_rational_size, _), x, [x]).
law(bounded(error, ( X is 1r3 ** 100, Y is 2 ** 5000, Y > 0 )), X, [X]) :- X is 1r3 ** 100.
law(bounded(error, _ is 1r3 ** 500), x, raises(resource_error(tripwire(max_rational_size, X)))) :- X is 1r3 ** 500.
law(bounded(float, X is 1r3 ** 500 + 1), X, [1.0]).
law(bounded(float, X is 2r3 * 3), X, [2]).
law(( bounded(error, true), X is 1r3 ** 500 * 3 ** 500 ), X, [1]).
law(set_prolog_flag(max_rational_size, -1), x, raises(domain_error(not_less_than_zero, -1))).
law(set_prolog_flag(max_rational_size_action, less), x, raises(domain_error(max_rational_size_action, less))).

/* ----- A goal that comes again and again ----- */

:- dynamic beats/2.
:- multifile prolog:heartbeat/0.
beats(count, 0).
prolog:heartbeat :- retract(user:beats(How, N)), N1 is N+1, assertz(user:beats(How, N1)), user:beaten(How).
beaten(count).
beaten(throw) :- throw(beat).
turns(0) :- !.
turns(N) :- N1 is N-1, atom_length(abc, _), member(_, [a,b]), !, turns(N1).
beaten(How, Goal, N) :-
    retractall(beats(_, _)), assertz(beats(How, 0)), under(heartbeat, 1600, Goal), beats(_, N).

law(( beaten(count, turns(20000), N), ( N > 20 -> R = many ; R = N ) ), R, [many]).
law(beaten(throw, turns(20000), _), x, throws(beat)).
law(( beaten(count, true, _), turns(20000), beats(_, N) ), N, [0]).
% With a beat before every goal the program still gets on.
law(( retractall(beats(_, _)), assertz(beats(count, 0)), under(heartbeat, 1, length(L, 3)) ), L, [[_,_,_]]).
law(under(heartbeat, -1, true), x, raises(domain_error(not_less_than_zero, -1))).
law(under(heartbeat, often, true), x, raises(type_error(integer, often))).

/* ----- One stream or two ----- */

paired(Goal, Pair) :-
    open_null_stream(Out), open_string("abc", In), stream_pair(Pair, In, Out),
    call_cleanup(Goal, close(Pair)).

law(heard(paired(line_count(P, N), P), Said), N-Said, [1-[pair]]).
law(heard(paired(seek(P, 1, bof, N), P), Said), N-Said, [1-[pair]]).
law(heard(paired(stream_property(P, mode(M)), P), Said), M-Said, [read-[]]).
law(( under(error_ambiguous_stream_pair, true, paired(catch(byte_count(P, _), error(E, _), true), P)),
      E = type_error(T, X), ( X == P -> R = pair ; R = X ) ), T-R, [stream-pair]).
law(paired(catch(set_stream(P, alias(two)), error(type_error(T, _), _), true), P), T, [stream]).

/* ----- Messages in the language of the reader ----- */

:- multifile prolog:message//1, prolog:message//2, prolog:error_message//2, prolog:deprecated//1, prolog:deprecated//2.
prolog:message(nl, good(day)) --> [ 'goedendag' ].
prolog:message(nl_BE, good(day)) --> [ 'goeiedag' ].
prolog:message(en, good(day)) --> [ 'hello' ].
prolog:message(good(_)) --> [ 'hm' ].
prolog:error_message(nl, type_error(Type, X)) --> [ 'geen ~w: ~w'-[Type, X] ].
prolog:deprecated(nl, old(X)) --> [ '~w is verouderd'-[X] ].
prolog:deprecated(old(X)) --> [ '~w is old'-[X] ].

says(Language, Message, Text) :- under(message_language, Language, message_to_codes_(Message, Text)).
message_to_codes_(Message, Text) :-
    phrase(prolog:translate_message(Message), Lines), text(print_message_lines(current_output, '', Lines), Text0),
    split_string(Text0, "", "\n", [Text]).

law(( member(L, [nl_BE, nl_NL, nl, en_GB, fr, 'C']), says(L, good(day), T) ), T,
    ["goeiedag", "goedendag", "goedendag", "hello", "hello", "hello"]).
law(says(nl, good(night), T), T, ["hm"]).
law(says('nl-BE', error(type_error(integer, a), _), T), T, ["geen integer: a"]).
law(( member(L, [nl, fr]), says(L, deprecated(old(x)), T) ), T, ["x is verouderd", "x is old"]).
law(set_prolog_flag(message_language, 1), x, raises(type_error(atom, 1))).

/* ----- Threads and prompts ----- */

in_thread(Goal, Result) :-
    thread_self(Me), thread_create(( call(Goal, X), thread_send_message(Me, result(X)) ), T), thread_join(T),
    thread_get_message(result(Result)).
flag(Flag, Value) :- current_prolog_flag(Flag, Value).

law(( flag(toplevel_thread, A), under(toplevel_thread, true, ( flag(toplevel_thread, B), in_thread(flag(toplevel_thread), C) )),
      flag(toplevel_thread, D) ), [A,B,C,D], [[false,true,false,false]]).
law(under(heartbeat, 5000000, in_thread(flag(heartbeat), N)), N, [5000000]).
law(( flag(debug_on_interrupt, A), under(debug_on_interrupt, true, ( flag(debug_on_interrupt, B), on_signal(int, H, H) )),
      flag(debug_on_interrupt, C) ), [A,B,H,C], [[false,true,debug,false]]).
law(( flag(debugger_write_options, L), member(max_depth(N), L), member(quoted(Q), L) ), N-Q, [10-true]).
law(under(halt_grace_time, 0.5, flag(halt_grace_time, T)), T, [0.5]).
law(set_prolog_flag(halt_grace_time, soon), x, raises(type_error(float, soon))).
law(under(toplevel_list_wfs_residual_program, perhaps, true), x, raises(type_error(bool, perhaps))).

/* ----- What becomes of a call without a definition ----- */

% The module user warns, because all that is loaded there counts on the error.
law(heard(under(unknown, fail, ( nowhere_defined(1) -> true ; true )), Said), Said, [[unknown]]).
law(heard(set_prolog_flag(unknown, error), Said), Said, [[]]).
law(heard(set_prolog_flag(m_quiet:unknown, fail), Said), Said, [[]]).
law(( \+ m_quiet:nowhere_defined(1) ), x, [x]).
law(set_prolog_flag(system:unknown, fail), x, raises(permission_error(modify, flag, unknown))).
law(set_prolog_flag(system:unknown, error), x, [x]).

:- initialization((check_laws('flag effects'), halt)).
