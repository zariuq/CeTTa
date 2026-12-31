% The general core of Prolog, ISO/IEC 13211-1 with its three corrigenda, by
% subclause. The text is plain ISO Prolog, so other systems can run it as well.
% It writes files into the current directory.
:- include('iso_cases.pl').
:- discontiguous(case/4).

put_codes([], _).
put_codes([C|Cs], S) :- put_code(S, C), put_codes(Cs, S).
all_codes(S, Codes) :- get_code(S, C), ( C =:= -1 -> Codes = [] ; Codes = [C|Cs], all_codes(S, Cs) ).
file(Codes) :- open('case.txt', write, S), put_codes(Codes, S), close(S).
file_is(Codes) :- open('case.txt', read, S), all_codes(S, Codes), close(S).
% S is a stream of the text Codes while Goal runs.
from(Codes, S, Goal) :-
    file(Codes), open('case.txt', read, S),
    catch(findall(S-Goal, Goal, L), Ball, (close(S), throw(Ball))), close(S), member_of(S-Goal, L).
reads(Codes, Term) :- from(Codes, S, read(S, Term)).
% Codes is what Goal writes to the stream S.
to(S, Goal, Codes) :- open('case.txt', write, S), once(Goal), close(S), file_is(Codes).
shows(Term, Options, Atom) :- to(S, write_term(S, Term, Options), Codes), atom_codes(Atom, Codes).

% 6.2 Prolog text and data.
:- dynamic(seen/1).
:- initialization(assertz(seen(first))).
:- initialization(assertz(seen(second))).
fact.
rule(X) :- member_of(X, [1,2]).
case('6.2.1.1', seen(X), X, [first,second]).
case('6.2.1.2', (fact, rule(X)), X, [1,2]).
case('6.2.2', reads("f(X, Y, X). g. ", T), T, [f(A,_,A)]).
case('6.2.2', reads("f(X) ", _), x, raises(syntax_error(_))).

% 6.3 Terms.
case('6.3.1.1', (X = 012, integer(X), Y = 1.25, float(Y)), X-Y, [12-1.25]).
case('6.3.1.2', (X = - 1, integer(X)), X, [-1]).
case('6.3.1.2', (X = -(1), compound(X)), x, [x]).
case('6.3.1.2', (X = (a- 1), X =.. L), L, [[-,a,1]]).
case('6.3.1.3', (atom([]), atom({}), atom(!), atom(;)), x, [x]).
case('6.3.2', f(_,_) = f(1,2), x, [x]).
case('6.3.2', (T = f(X,_,X), T = f(1,2,Z)), Z, [1]).
case('6.3.3', ('f'(a, -) =.. L), L, [[f,a,-]]).
case('6.3.3', reads("f(:-, a). ", T), T, [f((:-),a)]).
case('6.3.3', reads("f(a :- b). ", _), x, raises(syntax_error(_))).
case('6.3.3', reads("f (a). ", _), x, raises(syntax_error(_))).
case('6.3.4.1', (X = (a :- b, c ; d -> e), X =.. [F|_]), F, [(:-)]).
case('6.3.4.1', reads("a :- b :- c. ", _), x, raises(syntax_error(_))).
case('6.3.4.2', (- (1) =.. L), L, [[-,1]]).
case('6.3.4.2', 1 - 2 - 3 = X - 3, X, [1-2]).
case('6.3.4.2', (a, b, c) = (X, Y), X-Y, [a-(b,c)]).
case('6.3.4.2', 2 ** 3 = '**'(X, Y), X-Y, [2-3]).
case('6.3.4.3', op(200, xfy, ','), x, raises(permission_error(modify, operator, ','))).
case('6.3.4.3', (op(200, xf, mark), op(200, xfx, mark)), x,
     raises(permission_error(create, operator, mark))).
case('6.3.4.3', op(1000, xfy, '|'), x, raises(permission_error(create, operator, '|'))).
case('6.3.4.3', op(200, fy, []), x, raises(permission_error(create, operator, []))).
operators(1200, xfx, [(:-), (-->)]).
operators(1200, fx, [(:-), (?-)]).
operators(1100, xfy, [(;)]).
operators(1050, xfy, [(->)]).
operators(1000, xfy, [',']).
operators(900, fy, [(\+)]).
operators(700, xfx, [=, \=, ==, \==, @<, @=<, @>, @>=, =.., is, =:=, =\=, <, =<, >, >=]).
operators(500, yfx, [+, -, /\, \/]).
operators(400, yfx, [*, /, //, div, rem, mod, <<, >>]).
operators(200, xfx, [**]).
operators(200, xfy, [^]).
operators(200, fy, [+, -, \]).
case('6.3.4.4', (operators(P,T,Os), member_of(O,Os), \+ current_op(P,T,O)), P-T-O, []).
case('6.3.5', [a,b|T] = '.'(a,'.'(b,[c])), T, [[c]]).
case('6.3.5', [a,b|c] = '.'(a,T), T, ['.'(b,c)]).
case('6.3.6', ({a,b} =.. L), L, [[{},(a,b)]]).
case('6.3.7', "a""b" = L, L, [[97,34,98]]).
case('6.3.7', (member_of(F, [chars,atom,codes]), set_prolog_flag(double_quotes, F), reads("\"ab\". ", X)),
     X, [[a,b], ab, [97,98]]).

% 6.4 Tokens.
case('6.4.1', reads("a/* /* c */ - % d\n b. ", T), T, [a-b]).
case('6.4.2', (atom_length('don''t', M), atom_length(aB_1, N), atom_length(+*#, K)), M-N-K, [5-4-3]).
case('6.4.2', atom_length('a\
b', N), N, [2]).
case('6.4.2.1', atom_codes('\x41\\101\\n\\\'\"\`', L), L, [[65,65,10,92,39,34,96]]).
case('6.4.2.1', reads("'\\x41'. ", _), x, raises(syntax_error(_))).
case('6.4.2.1', reads("'a\nb'. ", _), x, raises(syntax_error(_))).
case('6.4.3', reads("f(_A, _, Bc, _A). ", T), T, [f(A,_,_,A)]).
case('6.4.4', member_of(X, [0'a, 0''', 0b101, 0o17, 0xFf, 0'\n]), X, [97,39,5,15,255,10]).
case('6.4.4', reads("0b2. ", _), x, raises(syntax_error(_))).
case('6.4.5', member_of(X, [1.5e3, 1.5E-1, 2.0e+2]), X, [1500.0,0.15,200.0]).
case('6.4.5', reads("1. 5. ", X), X, [1]).
case('6.4.6', "" = X, X, [[]]).
case('6.4.7', reads("`a`. ", _), x, raises(syntax_error(_))).
case('6.4.8', reads("[a|b,c]. ", _), x, raises(syntax_error(_))).
case('6.4.8', reads("a.b. ", _), x, raises(syntax_error(_))).

% 6.5, 6.6 Characters and their order.
case('6.5.1', atom_length(#$&*+-./:<=>?@^~\, N), N, [17]).
case('6.5.2', atom_length(aZ_09, N), N, [5]).
case('6.5.3', reads("[!,(;),'(']. ", L), L, [[!,(;),'(']]).
case('6.5.4', reads("\t\n a\n. ", T), T, [a]).
case('6.5.5', atom_codes('\\''"`', L), L, [[92,39,34,96]]).
case('6.6', (char_code(a,A), char_code(b,B), char_code('0',Z), char_code('9',N), X is B-A, Y is N-Z),
     X-Y, [1-9]).

% 7.1 to 7.3 Types, order and unification.
case('7.1.1', (X = Y, X == Y), x, [x]).
case('7.1.1', _ == _, x, []).
case('7.1.2', (X is 9223372036854775807 + 1, Y is -9223372036854775808 - 1), X-Y, [9223372036854775808-(-9223372036854775809)]).
case('7.1.2', (current_prolog_flag(integer_rounding_function,F), X is -7 // 2), F-X, [toward_zero-(-3)]).
% An integer of 71 bits in the operations that take or give one.
big(1180591620717411303424).
:- dynamic(sized/2).
case('7.1.2', (big(N), N =:= 2 ^ 70, M is -N, shows(f(N, M), [], A)), A, ['f(1180591620717411303424,-1180591620717411303424)']).
case('7.10.5', (big(N), to(S, write_canonical(S, p(N, 'A b')), Codes), joined(Codes, ". ", Text), reads(Text, T)), T, [p(1180591620717411303424, 'A b')]).
case('8.3.3', (big(N), integer(N), number(N), atomic(N), \+ float(N), \+ compound(N)), x, [x]).
case('8.4.1', (big(N), M is N + 1, N @< M, M @> 5, N == N, N \== M), x, [x]).
case('8.5.1', (big(N), functor(N, F, A)), F-A, [1180591620717411303424-0]).
case('8.5.1', (big(N), functor(_, f, N)), x, raises(resource_error(_))).
case('8.5.1', (big(N), M is -N, functor(_, f, M)), x, raises(domain_error(not_less_than_zero, -1180591620717411303424))).
case('8.5.2', (big(N), \+ arg(N, f(a), _)), x, [x]).
case('8.5.3', (big(N), N =.. L), L, [[1180591620717411303424]]).
case('8.9.2', (big(N), assertz(sized(N, large)), assertz(sized(1, small)), sized(N, X)), X, [large]).
case('8.9.3', (big(N), retract(sized(N, X)), \+ sized(N, _)), X, [large]).
case('8.10.3', (big(N), setof(X, member_of(X, [N, 1, N, a]), L)), L, [[1,1180591620717411303424,a]]).
case('8.14.3', (big(N), op(N, xfx, foo)), x, raises(domain_error(operator_priority, 1180591620717411303424))).
case('8.16.3', (big(N), \+ sub_atom(abc, N, _, _, _)), x, [x]).
case('8.16.6', (big(N), char_code(_, N)), x, raises(representation_error(character_code))).
case('8.16.8', (number_codes(N, "1180591620717411303425"), big(M), K is N - M), K, [1]).
case('8.16.8', (big(N), number_codes(N, L)), L, ["1180591620717411303424"]).
case('9.1.3', (big(N), X is N // 3, Y is N mod 7, Z is truncate(N * 1.0), W is min(N, 3)), [X,Y,Z,W], [[393530540239137101141,2,1180591620717411303424,3]]).
case('9.4.1', (big(N), X is N >> 68, Y is 1 >> N, Z is 1 << 70), [X,Y,Z], [[4,0,1180591620717411303424]]).
case('7.1.3', _ is 1.0e308 * 10.0, x, raises(evaluation_error(float_overflow))).
case('7.1.4', (atom('A b'), \+ atom("A b"), \+ atom(f(x))), x, [x]).
case('7.1.5', functor(f(a,b), N, A), N/A, [f/2]).
case('7.1.6.1', (subsumes_term(f(_,_), f(X,X)), \+ subsumes_term(f(X,X), f(_,_))), x, [x]).
case('7.1.6.3', bagof(X, Y^Z^member_of(X-Y-Z, [1-a-b,2-c-d]), L), L, [[1,2]]).
case('7.1.6.4', bagof(X, member_of(X-Y, [1-a,2-b,3-a]), L), Y-L, [a-[1,3], b-[2]]).
case('7.1.6.5', atom_chars(_, [a|_]), x, raises(instantiation_error)).
case('7.1.6.6', abolish(foo/a), x, raises(type_error(integer, a))).
case('7.2', sort([c, f(a), 2, _, 1.0, b, f(a,a), 1, g(a)], L), L, [[_, 1.0, 1, 2, b, c, f(a), g(a), f(a,a)]]).
case('7.3.1', f(X,b) = f(a,Y), X-Y, [a-b]).
case('7.3.2', f(X,X) = f(a,b), x, []).
case('7.3.3', unify_with_occurs_check(X, f(X)), x, []).
case('7.3.4', f(X,Y,1) = f(Y,2,1), X, [2]).

% 7.4 Prolog text.
:- dynamic(declared/0).
:- multifile(many/1).
many(1).
:- discontiguous(apart/1).
apart(1).
between.
apart(2).
:- op(700, xfx, relates).
related(a relates b).
:- char_conversion('&', ',').
converted(a&b).
:- char_conversion('&', '&').
:- ensure_loaded('iso_loaded.pl').
:- ensure_loaded('iso_loaded.pl').
:- set_prolog_flag(double_quotes, chars).
quoted("ab").
:- set_prolog_flag(double_quotes, codes).
case('7.4.2.1', declared, x, []).
case('7.4.2.2', many(X), X, [1]).
case('7.4.2.3', apart(X), X, [1,2]).
case('7.4.2.4', (related(T), T =.. L), L, [[relates,a,b]]).
case('7.4.2.5', converted(X, Y), X-Y, [a-b]).
case('7.4.2.6', seen(X), X, [first,second]).
case('7.4.2.7', joined(X, [b], [a,b]), X, [[a]]).
case('7.4.2.8', loaded(X), X, [once]).
case('7.4.2.9', quoted(X), X, [[a,b]]).
case('7.4.3', (between, rule(X)), X, [1,2]).

% 7.5, 7.6 The database and its terms.
:- dynamic(grows/1).
grows(1).
case('7.5.1', apart(X), X, [1,2]).
case('7.5.2', assertz(fact), x, raises(permission_error(modify, static_procedure, fact/0))).
case('7.5.3', clause(fact, _), x, raises(permission_error(access, private_procedure, fact/0))).
case('7.5.4', (grows(X), Y is X + 1, assertz(grows(Y))), X, [1]).
case('7.5.4', (grows(X), retract(grows(X))), X, [1,2]).
case('7.6.1', assertz((1 :- true)), x, raises(type_error(callable, 1))).
case('7.6.2', (assertz((calls(X) :- X)), clause(calls(Y), B)), Y-B, [Z-call(Z)]).
case('7.6.2', assertz((wrong :- 1)), x, raises(type_error(callable, 1))).
case('7.6.3', (assertz(head(X, a, X)), clause(head(Y, Z, W), true)), Y-Z-W, [U-a-U]).
case('7.6.4', (assertz((two :- a ; b -> c, !)), clause(two, B)), B, [(a ; b -> c, !)]).

% 7.7 Execution.
case('7.7.4', member_of(X, [a]), X, [a]).
case('7.7.5', (member_of(X, [1,2]), X = 3), X, []).
case('7.7.6', (member_of(X, [1,2,3]), X > 1), X, [2,3]).
case('7.7.7', nowhere(1), x, raises(existence_error(procedure, nowhere/1))).
case('7.7.7', (set_prolog_flag(unknown, fail), ( nowhere(1) -> R = yes ; R = no ),
               set_prolog_flag(unknown, error)), R, [no]).
case('7.7.8', (( X = 1 ; X = 2 ), Y = X, Y = 2), X-Y, [2-2]).
case('7.7.9', rule(X), X, [1,2]).
case('7.7.10', rule(3), x, []).
case('7.7.11', atom_length(abc, N), N, [3]).
case('7.7.12', ( fail ; true ), x, [x]).

% 7.8 Control constructs.
cuts(1) :- !.
cuts(2).
case('7.8.1', true, x, [x]).
case('7.8.2', fail, x, []).
case('7.8.3', (X = (member_of(Y, [1,2]), !), ( call(X) ; Y = 3 )), Y, [1,3]).
case('7.8.3', call((fail, 1)), x, raises(type_error(callable, (fail,1)))).
case('7.8.3', call(_), x, raises(instantiation_error)).
case('7.8.4', cuts(X), X, [1]).
case('7.8.4', (( member_of(X, [1,2]), ! ; X = 3 )), X, [1]).
case('7.8.5', (X = 1, Y = X), Y, [1]).
case('7.8.6', ( X = 1 ; X = 2 ), X, [1,2]).
case('7.8.7', ( member_of(X, [1,2]) -> true ), X, [1]).
case('7.8.7', ( fail -> true ), x, []).
case('7.8.8', ( fail -> X = 1 ; X = 2 ), X, [2]).
case('7.8.8', ( member_of(X, [1,2]) -> Y = X ; Y = 3 ), Y, [1]).
case('7.8.9', catch(member_of(X, [1,2]), _, true), X, [1,2]).
case('7.8.9', catch((X = 1, throw(ball(X))), ball(Y), true), X-Y, [_-1]).
case('7.8.9', catch(catch(throw(a), b, true), X, true), X, [a]).
case('7.8.10', throw(_), x, raises(instantiation_error)).
case('7.8.10', (T = f(X,X), catch(throw(T), Y, true)), Y, [f(A,A)]).

% 7.9 Expressions.
case('7.9.1', X is 1 + 2 * 3 - 4 // 2, X, [5]).
case('7.9.2', _ is foo, x, raises(type_error(evaluable, foo/0))).
case('7.9.2', _ is foo(1), x, raises(type_error(evaluable, foo/1))).
case('7.9.2', _ is 1 + _, x, raises(instantiation_error)).

% 7.10 Input and output.
case('7.10.1', open('no/such/file', read, _), x, raises(existence_error(source_sink, 'no/such/file'))).
case('7.10.2.1', (file("a"), open('case.txt', read, S), ( ground(S), \+ atom(S) -> R = yes ; R = no ), close(S)),
     R, [yes]).
case('7.10.2.2', (file("a"), open('case.txt', read, S, [alias(chars)]), get_char(chars, C), close(S)), C, [a]).
case('7.10.2.2', (file("a"), open('case.txt', read, S), close(S), get_char(S, _)), x,
     raises(existence_error(stream, _))).
case('7.10.2.3', (stream_property(S, alias(user_input)), stream_property(S, input)), x, [x]).
case('7.10.2.4', from("ab", S, (current_input(Old), set_input(S), get_char(C), set_input(Old))), C, [a]).
case('7.10.2.5', from("ab", S, put_char(S, a)), x, raises(permission_error(output, stream, _))).
% The strict profile names the implicit stream as the standard does, iso gives the stream.
case('7.10.2.5', (catch(put_byte(1), error(permission_error(output, text_stream, C), _), true),
                  nonvar(C), ( C == current_output_stream -> true ; current_output(C) )), x, [x]).
case('7.10.2.6', from("a", S, (get_char(S, _), get_char(S, C))), C, [end_of_file]).
case('7.10.2.8', from("abc", S, (stream_property(S, position(P)), get_char(S, _), get_char(S, _),
                                 set_stream_position(S, P), get_char(S, C))), C, [a]).
case('7.10.2.9', (file(""), open('case.txt', read, S, [eof_action(error)]), get_char(S, _),
                  catch(get_char(S, _), error(permission_error(D, T, _), _), true), close(S)), D-T,
     [input-past_end_of_stream]).
case('7.10.2.9', (file(""), open('case.txt', read, S, [eof_action(eof_code)]), get_char(S, _),
                  get_char(S, C), close(S)), C, [end_of_file]).
case('7.10.2.11', (open('case.txt', write, S, [type(binary)]), put_byte(S, 200), close(S),
                   open('case.txt', read, R, [type(binary)]), get_byte(R, B), close(R)), B, [200]).
case('7.10.2.12', (file("a"), open('case.txt', read, S), close(S, [force(true)])), x, [x]).
case('7.10.2.13', from("a", S, (member_of(P, [input,mode(_),type(_),end_of_stream(_)]), stream_property(S, P))),
     P, [input, mode(read), type(text), end_of_stream(not)]).
case('7.10.3', from("f(X, Y, X, _). ", S, read_term(S, T, [variables(V), variable_names(N), singletons(O)])),
     T-V-N-O, [f(A,B,A,C)-[A,B,C]-['X'=A,'Y'=B]-['Y'=B]]).
case('7.10.4', shows('A b'+[1], [quoted(true),ignore_ops(true)], A), A, ['+(''A b'',''.''(1,[]))']).
case('7.10.4', shows(f('$VAR'(1),'$VAR'(27)), [numbervars(true)], A), A, ['f(B,B1)']).
case('7.10.4', shows(f(X,Y), [variable_names(['X'=X,'Y'=Y])], A), A, ['f(X,Y)']).
case('7.10.5', shows(1-(2-3), [], A), A, ['1-(2-3)']).
case('7.10.5', shows(-(1), [], A), A, ['- (1)']).
case('7.10.5', shows([a,b|c], [], A), A, ['[a,b|c]']).
case('7.10.5', shows({a,b}, [], A), A, ['{a,b}']).
case('7.10.5', shows((:- a, b), [], A), A, [':-a,b']).

% 7.11, 7.12 Flags and errors.
case('7.11.1', (current_prolog_flag(bounded, false), \+ current_prolog_flag(min_integer, _), \+ current_prolog_flag(max_integer, _)), x, [x]).
case('7.11.1', set_prolog_flag(bounded, true), x, raises(permission_error(modify, flag, bounded))).
case('7.11.2', (member_of(F, [char_conversion,debug,unknown,double_quotes]), current_prolog_flag(F, V)), F-V,
     [char_conversion-on, debug-off, unknown-error, double_quotes-codes]).
case('7.11.2', current_prolog_flag(max_arity, _), x, [x]).
case('7.11.2', set_prolog_flag(unknown, perhaps), x, raises(domain_error(flag_value, unknown+perhaps))).
case('7.12.1', (X = 1, catch(( X = 1, Y = 2, atom_length(Y, _) ), error(E, _), true)), X-Y-E,
     [1-_-type_error(atom, 2)]).
case('7.12.2', (member_of(G, [atom_length(_,_), atom_length(1,_), atom_length(a,-1), nowhere, assertz(true),
                              char_code(_,-1), _ is 1 // 0, open(f,read,taken)]),
                catch(G, error(E,_), true)), E,
     [instantiation_error, type_error(atom,1), domain_error(not_less_than_zero,-1),
      existence_error(procedure,nowhere/0), permission_error(modify,static_procedure,true/0),
      representation_error(character_code), evaluation_error(zero_divisor), uninstantiation_error(taken)]).
case('7.12.2', number_codes(_, "1x"), x, raises(syntax_error(_))).

% 8.2 to 8.5 Terms.
case('8.2.1', f(X) = f(1), X, [1]).
case('8.2.2', unify_with_occurs_check(f(X,1), f(a,Y)), X-Y, [a-1]).
case('8.2.3', f(X,1) \= f(2,X), x, [x]).
case('8.2.3', _ \= 1, x, []).
case('8.2.4', (subsumes_term(f(_), f(a)), \+ subsumes_term(f(a), f(_))), x, [x]).
case('8.2.4', (subsumes_term(X, 1), var(X)), x, [x]).
types([var(_), atom(a), integer(1), float(1.0), atomic(a), compound(f(a)), nonvar(a), number(1), callable(a),
       ground(f(a)), acyclic_term(f(_))]).
others([var(a), atom(1), integer(1.0), float(1), atomic(f(a)), compound(a), nonvar(_), number(a), callable(1),
        ground(f(_))]).
nth(1, [X|_], X).
nth(N, [_|Xs], X) :- N > 1, M is N - 1, nth(M, Xs, X).
type_case('8.3.1', 1).
type_case('8.3.2', 2).
type_case('8.3.3', 3).
type_case('8.3.4', 4).
type_case('8.3.5', 5).
type_case('8.3.6', 6).
type_case('8.3.7', 7).
type_case('8.3.8', 8).
type_case('8.3.9', 9).
type_case('8.3.10', 10).
case(Clause, (types(Ts), nth(N, Ts, Yes), Yes, others(Os), nth(N, Os, No), \+ No), x, [x]) :- type_case(Clause, N).
case('8.3.11', (types(Ts), nth(11, Ts, Yes), Yes), x, [x]).
case('8.4.1', (a @< b, 1 @=< a, f(a) @> z, b @>= b, a == a, a \== b), x, [x]).
case('8.4.2', compare(O, f(a), f(b)), O, [<]).
case('8.4.2', compare(z, a, b), x, raises(domain_error(order, z))).
case('8.4.3', sort([b,a,b], L), L, [[a,b]]).
case('8.4.3', sort([b|_], _), x, raises(instantiation_error)).
case('8.4.4', keysort([b-1,a-2,b-0,a-1], L), L, [[a-2,a-1,b-1,b-0]]).
case('8.4.4', keysort([a], _), x, raises(type_error(pair, a))).
case('8.5.1', functor(T, f, 2), T, [f(_,_)]).
case('8.5.1', functor(_, _, 2), x, raises(instantiation_error)).
case('8.5.2', arg(N, f(a,b), A), N-A, raises(instantiation_error)).
case('8.5.2', (arg(2, f(a,b), A), \+ arg(3, f(a,b), _)), A, [b]).
case('8.5.3', (f(a) =.. L, T =.. [g,1]), L-T, [[f,a]-g(1)]).
case('8.5.3', _ =.. [f(a),1], x, raises(type_error(atom, f(a)))).
case('8.5.3', _ =.. [f(a)], x, raises(type_error(atomic, f(a)))).
case('8.5.4', copy_term(f(X,X,_), T), T, [f(A,A,_)]).
case('8.5.5', term_variables(f(X,g(Y),X), L), L-X-Y, [[A,B]-A-B]).

% 8.6 to 8.10 Arithmetic, clauses and all solutions.
case('8.6.1', X is 7 mod 4, X, [3]).
case('8.6.1', 1.0 is 1, x, []).
case('8.7.1', (1 =:= 1.0, 1 =\= 2, 1 < 2, 1 =< 1, 2 > 1, 2 >= 2), x, [x]).
case('8.7.1', a < 1, x, raises(type_error(evaluable, a/0))).
case('8.8.1', (assertz((held(X) :- X > 0, true)), clause(held(Y), B)), Y-B, [Z-(Z > 0, true)]).
case('8.8.1', clause(_, true), x, raises(instantiation_error)).
case('8.8.2', (current_predicate(joined/N), \+ current_predicate(atom_length/_)), N, [3]).
case('8.8.2', current_predicate(4), x, raises(type_error(predicate_indicator, 4))).
case('8.9.1', (asserta(stack(1)), asserta(stack(2)), stack(X)), X, [2,1]).
case('8.9.2', (assertz(queue(1)), assertz(queue(2)), queue(X)), X, [1,2]).
case('8.9.3', (retract(queue(X)), X > 1), X, [2]).
case('8.9.3', retract((rule(_) :- _)), x, raises(permission_error(modify, static_procedure, rule/1))).
case('8.9.4', (assertz(gone(1)), abolish(gone/1), gone(_)), x, raises(existence_error(procedure, gone/1))).
case('8.9.5', (assertz(some(1)), assertz(some(2)), retractall(some(1)), some(X)), X, [2]).
case('8.9.5', (retractall(never(_)), \+ never(_)), x, [x]).
case('8.10.1', findall(X-_, member_of(X, [1,2]), L), L, [[1-_,2-_]]).
case('8.10.1', findall(X, fail, L), L, [[]]).
case('8.10.1', findall(_, true, [a|b]), x, raises(type_error(list, [a|b]))).
case('8.10.2', bagof(X, member_of(X-Y, [2-a,1-b,2-a]), L), Y-L, [a-[2,2], b-[1]]).
case('8.10.2', bagof(X, member_of(X, []), _), x, []).
case('8.10.3', setof(X, member_of(X, [b,a,b]), L), L, [[a,b]]).
case('8.10.3', setof(X, Y^member_of(X-Y, [2-a,1-b]), L), L, [[1,2]]).

% 8.11 Streams.
case('8.11.1', current_input(foo), x, raises(domain_error(stream, foo))).
case('8.11.2', (current_output(S), stream_property(S, output)), x, [x]).
case('8.11.3', set_input(_), x, raises(instantiation_error)).
case('8.11.4', to(S, (current_output(Old), set_output(S), write(a), set_output(Old)), L), L, ["a"]).
case('8.11.5', (file("a"), open('case.txt', append, S), put_char(S, b), close(S), file_is(L)), L, ["ab"]).
case('8.11.5', open(f, neither, _), x, raises(domain_error(io_mode, neither))).
case('8.11.6', close(_), x, raises(instantiation_error)).
case('8.11.7', to(S, (put_char(S, a), flush_output(S)), L), L, ["a"]).
case('8.11.8', from("a", S, (at_end_of_stream(S) -> R = yes ; R = no)), R, [no]).
case('8.11.8', from("a", S, (get_char(S, _), get_char(S, _), at_end_of_stream(S))), x, [x]).
case('8.11.8', stream_property(_, foo), x, raises(domain_error(stream_property, foo))).
case('8.11.9', from("a", S, set_stream_position(S, _)), x, raises(instantiation_error)).

% 8.12, 8.13 Characters, codes and bytes.
case('8.12.1', from("ab", S, (get_char(S, A), get_code(S, B), get_code(S, C))), A-B-C, [a-98-(-1)]).
case('8.12.2', from("ab", S, (peek_char(S, A), peek_code(S, B), get_char(S, C))), A-B-C, [a-97-a]).
case('8.12.3', to(S, (put_char(S, a), put_code(S, 98), nl(S)), L), L, ["ab\n"]).
case('8.12.3', put_char(ab), x, raises(type_error(character, ab))).
binary(Bytes, S, Goal) :-
    open('case.txt', write, W, [type(binary)]), put_bytes(Bytes, W), close(W),
    open('case.txt', read, S, [type(binary)]), once(Goal), close(S).
put_bytes([], _).
put_bytes([B|Bs], S) :- put_byte(S, B), put_bytes(Bs, S).
case('8.13.1', binary([0,255], S, (get_byte(S, A), get_byte(S, B), get_byte(S, C))), A-B-C, [0-255-(-1)]).
case('8.13.2', binary([7], S, (peek_byte(S, A), get_byte(S, B))), A-B, [7-7]).
case('8.13.3', binary([1,2,3], S, (get_byte(S, _), get_byte(S, B))), B, [2]).
case('8.13.3', from("a", S, get_byte(S, _)), x, raises(permission_error(input, text_stream, _))).

% 8.14 Terms.
case('8.14.1', from("a. b. ", S, (read(S, A), read(S, B), read(S, C))), A-B-C, [a-b-end_of_file]).
case('8.14.1', from("a. ", S, read_term(S, _, [foo])), x, raises(domain_error(read_option, foo))).
case('8.14.2', to(S, (write(S, 'A'+b), writeq(S, 'A'), write_canonical(S, [a])), L), L, ["A+b'A''.'(a,[])"]).
case('8.14.2', write_term(a, [quoted(true)|_]), x, raises(instantiation_error)).
case('8.14.3', (op(700, xfx, near), reads("a near b. ", T), op(0, xfx, near), T =.. L, \+ current_op(_, _, near)),
     L, [[near,a,b]]).
case('8.14.3', op(1201, xfx, a), x, raises(domain_error(operator_priority, 1201))).
case('8.14.4', current_op(P, T, is), P-T, [700-xfx]).
case('8.14.4', current_op(1201, _, _), x, raises(domain_error(operator_priority, 1201))).
case('8.14.5', (char_conversion('&', '|'), reads("[a & b]. ", T), char_conversion('&', '&')), T, [[a|b]]).
case('8.14.6', (char_conversion('&', '|'), findall(X, current_char_conversion('&', X), L),
                char_conversion('&', '&')), L, [['|']]).
case('8.14.6', current_char_conversion('&', _), x, []).

% 8.15 to 8.17 Control, atoms, numbers and the system.
case('8.15.1', (\+ fail, \+ \+ X = 1), X, [_]).
case('8.15.1', \+ 1, x, raises(type_error(callable, 1))).
case('8.15.2', once(member_of(X, [1,2])), X, [1]).
case('8.15.3', (repeat, !), x, [x]).
case('8.15.4', call(joined([a]), [b], L), L, [[a,b]]).
case('8.15.4', call(call(joined, [a]), [b], L), L, [[a,b]]).
case('8.15.5', false, x, []).
case('8.16.1', atom_length('', N), N, [0]).
case('8.16.1', atom_length(a, b), x, raises(type_error(integer, b))).
case('8.16.2', atom_concat(X, Y, ab), X-Y, [''-ab, a-b, ab-'']).
case('8.16.2', atom_concat(_, b, _), x, raises(instantiation_error)).
case('8.16.3', sub_atom(abcab, B, _, A, ab), B-A, [0-3, 3-0]).
case('8.16.3', sub_atom(ab, 0, L, _, S), L-S, [0-'', 1-a, 2-ab]).
case('8.16.4', (atom_chars(ab, L), atom_chars(X, [c,d])), L-X, [[a,b]-cd]).
case('8.16.5', (atom_codes(ab, L), atom_codes(X, [99])), L-X, [[97,98]-c]).
case('8.16.6', (char_code(a, X), char_code(Y, 98)), X-Y, [97-b]).
case('8.16.7', (number_chars(X, [' ','1','2']), number_chars(34, L)), X-L, [12-['3','4']]).
case('8.16.7', number_chars(_, ['1',' ']), x, raises(syntax_error(_))).
case('8.16.8', (number_codes(X, "0'a"), number_codes(Y, "-1.5")), X-Y, [97-(-1.5)]).
case('8.17.1', set_prolog_flag(_, a), x, raises(instantiation_error)).
case('8.17.2', current_prolog_flag(1, _), x, raises(type_error(atom, 1))).
case('8.17.3', current_predicate(halt/_), x, []).
case('8.17.4', halt(a), x, raises(type_error(integer, a))).

% 9 Arithmetic. The values of functions that approximate are compared up to 1.0e-9.
near(X, Y) :- D is abs(X - Y), D < 1.0e-9.
case('9.1.1', X is 2 + 3 - 1, X, [4]).
case('9.1.2', X is 2 + 0.5, X, [2.5]).
case('9.1.3', (X is 7 // 2, Y is -7 // 2, Z is -7 div 2), X-Y-Z, [3-(-3)-(-4)]).
case('9.1.3', (X is -7 rem 2, Y is -7 mod 2), X-Y, [-1-1]).
case('9.1.4', X is 7 / 2, X, [3.5]).
case('9.1.4', _ is 1 / 0, x, raises(evaluation_error(zero_divisor))).
case('9.1.5', (X is floor(-1.5), Y is ceiling(-1.5), Z is round(1.5), W is truncate(-1.5)), X-Y-Z-W,
     [-2-(-1)-2-(-1)]).
case('9.1.6', (X is float_integer_part(-1.5), Y is float_fractional_part(-1.5), Z is float(1)), X-Y-Z,
     [-1.0-(-0.5)-1.0]).
case('9.1.7', (X is -(3), Y is abs(-3), Z is sign(-3), W is +(3), V is sign(-2.5)), X-Y-Z-W-V, [-3-3-(-1)-3-(-1.0)]).
case('9.3.1', (X is 2 ** 3, Y is 2 ** 3.0), X-Y, [8.0-8.0]).
case('9.3.2', (X is sin(0.5), near(X, 0.479425538604203)), x, [x]).
case('9.3.3', (X is cos(0.5), near(X, 0.8775825618903728)), x, [x]).
case('9.3.4', (X is atan(1), near(X, 0.7853981633974483)), x, [x]).
case('9.3.5', (X is exp(1), near(X, 2.718281828459045)), x, [x]).
case('9.3.6', (X is log(2), near(X, 0.6931471805599453)), x, [x]).
case('9.3.6', _ is log(0), x, raises(evaluation_error(undefined))).
case('9.3.7', X is sqrt(4), X, [2.0]).
case('9.3.8', (X is max(2, 3), Y is max(2, 3.0)), X-Y, [3-3.0]).
case('9.3.9', X is min(2, 3), X, [2]).
case('9.3.10', (X is 2 ^ 3, Y is 2.0 ^ 3, Z is 1 ^ (-1)), X-Y-Z, [8-8.0-1]).
case('9.3.10', _ is 2 ^ (-1), x, raises(type_error(float, 2))).
case('9.3.10', _ is 0 ^ (-1), x, raises(evaluation_error(undefined))).
case('9.3.11', (X is asin(1), near(X, 1.5707963267948966)), x, [x]).
case('9.3.12', (X is acos(0.5), near(X, 1.0471975511965979)), x, [x]).
case('9.3.13', (X is atan2(1, -1), near(X, 2.356194490192345)), x, [x]).
case('9.3.13', _ is atan2(0, 0), x, raises(evaluation_error(undefined))).
case('9.3.14', (X is tan(0.5), near(X, 0.5463024898437905)), x, [x]).
case('9.3.15', (X is pi, near(X, 3.141592653589793)), x, [x]).
case('9.4.1', X is 16 >> 2, X, [4]).
case('9.4.2', X is 16 << 2, X, [64]).
case('9.4.3', X is 10 /\ 12, X, [8]).
case('9.4.4', X is 10 \/ 12, X, [14]).
case('9.4.5', X is \ 5, X, [-6]).
case('9.4.6', X is xor(10, 12), X, [6]).
case('9.4.6', _ is xor(1.0, 1), x, raises(type_error(integer, 1.0))).

:- initialization(check_cases('ISO/IEC 13211-1')).
