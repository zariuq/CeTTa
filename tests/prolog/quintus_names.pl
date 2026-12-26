:- use_module(laws).
:- use_module(library(quintus)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Predicates of Quintus Prolog. */
result(Goal, Result, Shown) :-
    ( catch(Goal, error(E, _), true) -> ( var(E) -> Shown = Result ; Shown = E ) ; Shown = no ).
/* in_file(+Text, -File, :Goal) */
:- meta_predicate in_file(+, -, 0).
in_file(Text, File, Goal) :-
    tmp_file_stream(File, Out, [encoding(utf8), extension(pl)]), write(Out, Text), close(Out),
    call_cleanup(once(Goal), delete_file(File)).

/* Arithmetic. */
law(( member(G-X, [abs(-3, X)-X, abs(1-2.5, X)-X, sin(0, X)-X, cos(0, X)-X, tan(0, X)-X, log(1, X)-X,
     log10(100, X)-X, pow(2, 3, X)-X, pow(2, 0.5, X)-X, pow(2.0, 3, X)-X, ceiling(1.2, X)-X,
     floor(-1.2, X)-X, round(2.5, X)-X, sqrt(4, X)-X, acos(1, X)-X, asin(0, X)-X, atan(0, X)-X,
     atan2(0, -1, X)-X, sign(-3, X)-X, sign(2.5, X)-X]), call(G) ), X,
    [3, 1.5, 0.0, 1.0, 0.0, 0.0, 2.0, 8, 1.4142135623730951, 8.0, 2, -2, 3, 2.0, 0.0, 0.0, 0.0,
     3.141592653589793, -1, 1.0]).
law(( member(G, [abs(a, _), floor(_, _), sqrt(-1, _), abs(-3, 3), abs(-3, -3), sin(0, 0)]),
     result(G, yes, R) ), R,
    [type_error(evaluable, a/0), instantiation_error, evaluation_error(undefined), yes, no, no]).

/* Terms. */
law(genarg(N, f(a, B, c), A), N-A-B, [1-a-_, 2-A-A, 3-c-_]).
law(( member(G, [genarg(3, f(a), _), genarg(_, a, _), genarg(_, _, _), genarg(x, f(a), _)]),
     result(G, yes, R) ), R,
    [no, type_error(compound, a), instantiation_error, type_error(integer, x)]).
law(( member(X, [a, _, 1, "s", [], f(x), [a]]), ( simple(X) -> R = yes ; R = no ) ), R,
    [yes, yes, yes, yes, yes, no, no]).
law(( atom_char(a, X), atom_char(Y, 98), ( atom_char(a, 98) -> Z = yes ; Z = no ) ), [X, Y, Z],
    [[97, b, no]]).
law(( member(X, [1, 2]), ( X =:= 1 -> R = one ; otherwise -> R = other ) ), R, [one, other]).

/* midstring(ABC, B, AC, LengthA, LengthB, LengthC) */
law(midstring(ab, B, AC, LA, LB, LC), [B, AC, LA, LB, LC],
    [['', ab, 0, 0, 2], [a, b, 0, 1, 1], [ab, '', 0, 2, 0], ['', ab, 1, 0, 1], [b, a, 1, 1, 0],
     ['', ab, 2, 0, 0]]).
law(midstring(abcbd, b, AC), AC, [acbd, abcd]).
law(( member(G-X, [midstring(abc, X, _, 1, 1)-X, midstring(abc, X, ac)-X,
     midstring(abc, bc, X, _, _, 0)-X, midstring("abc", X, _, _, 2)-X, midstring(aaa, a, X)-X,
     midstring(abc, X, _, 4)-X, midstring(123, X, _, 1, 1)-X]), findall(X, G, Xs) ), Xs,
    [[b], [b], [a], [ab, bc], [aa, aa, aa], [], ['2']]).
law(midstring(ABC, x, ab, LA, LB, LC), [ABC, LA, LB, LC],
    [[xab, 0, 1, 2], [axb, 1, 1, 1], [abx, 2, 1, 0]]).
law(( member(G, [midstring(_, _, _), midstring(_, b, _), midstring(f(x), _, _),
     midstring(abc, _, _, a)]), result(G, yes, R) ), R,
    [instantiation_error, instantiation_error, type_error(atom, f(x)), type_error(integer, a)]).

/* Errors. */
law(( member(G, [on_exception(X, throw(b), Y = X), on_exception(f(X), throw(f(1)), Y = X),
     on_exception(_, member(Y, [1, 2]), true), on_exception(X, raise_exception(c), Y = X),
     on_exception(_, fail, true)]), findall(X-Y, G, L) ), L, [[b-b], [1-1], [_-1, _-2], [c-c], []]).
law(( catch(on_exception(a, raise_exception(b), true), E, true) ), E, [b]).
law(( result(raise_exception(_), yes, R) ), R, [instantiation_error]).

/* Streams. */
law(( in_file('one\ntwo\nthree', F, ( open(F, read, S), get_char(S, _), skip_line(S), get_char(S, A),
     stream_position(S, P, P), skip_line(S), get_char(S, B), stream_position(S, _, P), get_char(S, C),
     skip_line(S), skip_line(S), get_char(S, D), close(S) )) ), [A, B, C, D], [[t, t, w, end_of_file]]).
law(( in_file('one\n', F, ( open(F, read, S), findall(M, ( current_stream(O, M, S), O == F ), L),
     findall(M, current_stream(F, M, _), L1), close(S),
     findall(M, current_stream(F, M, _), L2) )) ), [L, L1, L2], [[[read], [read], []]]).
law(( open_string("a", S), findall(O-M, current_stream(O, M, S), L), close(S) ), L, [[[]-read]]).
law(( member(N, [0, 1, 2]), current_stream(N, M, S), ( stream_property(S, alias(A)),
     memberchk(A, [user_input, user_output, user_error]) -> true ) ), N-M-A,
    [0-read-user_input, 1-write-user_output, 2-write-user_error]).
law(( member(G, [skip_line(_), skip_line(no_such_stream), current_stream(_, _, no_such_stream)]),
     result(G, yes, R) ), R,
    [instantiation_error, existence_error(stream, no_such_stream),
     existence_error(stream, no_such_stream)]).

/* The system. */
law(( in_file('in_the_file(1).\n', F, ( result(unix(access(F, 0)), yes, A),
     result(unix(access(F, 1)), yes, B), compile(F), user:in_the_file(X),
     user:retractall(in_the_file(_)) )), result(unix(access(F, 0)), yes, C) ), [A, B, C, X],
    raises(permission_error(modify, static_procedure, in_the_file/1))).
law(( member(G, [unix(system(true)), unix(system(false)), unix(shell('exit 0')), unix(other), unix(_),
     unix(cd('no/such/directory')), compile('no/such/file'), compile([])]), result(G, yes, R) ), R,
    [yes, no, yes, no, instantiation_error, existence_error(directory, 'no/such/directory'),
     existence_error(source_sink, 'no/such/file'), yes]).
law(( unix(args(As)), unix(argv(Bs)), length(As, N), length(Bs, M), As = [A|_], Bs = [B|_],
     ( N =:= M, A == B -> R = same ; R = other ) ), R, [same]).
law(( prolog_flag(version, V), sub_atom(V, 0, 11, _, S), prolog_flag(bounded, B),
     findall(x, prolog_flag(no_such_flag, _), L) ), [S, B, L], [['SWI-Prolog ', false, []]]).
law(( date(date(Y, M, D)), get_time(T), stamp_date_time(T, date(Y1, M1, D1, _, _, _, _, _, _), local),
     ( [Y, M, D] == [Y1, M1, D1] -> R = same ; R = other ) ), R, [same]).
law(( no_style_check(single_var), no_style_check(discontiguous), style_check(+singleton),
     style_check(+discontiguous), result(no_style_check(other), yes, R) ), R,
    [domain_error(style_name, other)]).

:- initialization(( check_laws(quintus_names), halt )).
