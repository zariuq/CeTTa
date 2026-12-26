% How terms are written so that they are read again as they were.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

:- op(700, xfx, ===>).
:- op(200, xfy, ^^).
:- op(9, fx, #).
:- multifile user:portray/1.
:- dynamic user:portray/1.
user:portray(secret) :- write('***').

% The text of a term, which is the same by each way to it, and read again it is the same term.
text(T, S) :-
    term_to_atom(T, A), term_string(T, S), term_string(T, S1, []), format(string(S2), "~q", [T]),
    with_output_to(string(S3), writeq(T)), atom_string(A, S0),
    (   maplist(==(S), [S0, S1, S2, S3]) -> true ; throw(texts_differ(S, S0, S1, S2, S3))   ),
    term_to_atom(U, A),
    (   U =@= T -> true ; throw(read_as_other(S, U))   ).
law((member(T, [a, 'A b', 'Abc'(d), 'hello world'(x), [], '[]', {}, '{}'(x), {a, b}, ',', '|', ;, !,
     '\n', '\t', 'a\\b', 'a\nb''', '', ' ', 'é', 'É', "é", "", "a\nb\"", 'a'()]), text(T, S)), S,
    ["a", "'A b'", "'Abc'(d)", "'hello world'(x)", "[]", "'[]'", "{}", "{x}", "{a,b}", "','", "'|'",
     ";", "!", "'\\n'", "'\\t'", "'a\\\\b'", "'a\\nb\\''", "''", "' '", "é", "'É'", "\"é\"", "\"\"",
     "\"a\\nb\\\"\"", "a()"]).
law((member(T, [[a, b|c], [a], [a = b|c], [-], [-, -], [(a, b)], [(a :- b)], [* | +], f((a, b)),
     f((a :- b)), f(;), f(','), f((:-)), f(a, -), f(*, +), f(''), [(:-)], '|'(a, b), (a | b), ;(a),
     ','(a)]), text(T, S)), S,
    ["[a,b|c]", "[a]", "[a=b|c]", "[-]", "[-,-]", "[(a,b)]", "[(a:-b)]", "[*|+]", "f((a,b))",
     "f((a:-b))", "f(;)", "f(',')", "f(:-)", "f(a,-)", "f(*,+)", "f('')", "[:-]", "a|b", "a|b", ";(a)",
     "','(a)"]).
law((member(T, [- 1, -(1), 1 - 2, -(-(1)), - a, -(-(a)), -(-), -(a), \+a, \+ (a, b), \+ (-), \+ [a],
     -[a], - {a}, -((a, b)), \ (\), - - a, 1 - (2 - 3), 1-2-3, a = (\+b), a - (-1), a - -1, a - (- 1),
     -(2)^2, (-2)^2, -2^2, -(2^2), 2 ** -1, 1 = (:-), (:-) = 1, * = *, -(*), p:(a, b), a:b:c]),
     text(T, S)), S,
    ["- 1", "- 1", "1-2", "- - 1", "-a", "- -a", "- (-)", "-a", "\\+a", "\\+ (a,b)", "\\+ (-)",
     "\\+[a]", "-[a]", "- {a}", "- (a,b)", "\\ (\\)", "- -a", "1-(2-3)", "1-2-3", "a=(\\+b)", "a- -1",
     "a- -1", "a- - 1", "(- 2)^2", "-2^2", "-2^2", "- 2^2", "2** -1", "1=(:-)", "(:-)=1", "(*)=(*)",
     "- (*)", "p:(a,b)", "a:b:c"]).
law((member(T, [(a :- b, c ; d -> e), (a, b), (a :- b), (a --> b), (:- dynamic a), (dynamic a, b),
     (a, b, c), ((a, b), c), ((a ; b) ; c), ((a -> b) -> c), (a :- (b :- c)), \+ (- , a), @(a),
     a*(b+c)*d, (a*b)*c, a*(b*c), 2^3^4, (2^3)^4]), text(T, S)), S,
    ["a:-b,c;d->e", "a,b", "a:-b", "a-->b", ":-dynamic a", "dynamic a,b", "a,b,c", "(a,b),c", "(a;b);c",
     "(a->b)->c", "a:-(b:-c)", "\\+ ((-),a)", "@(a)", "a*(b+c)*d", "a*b*c", "a*(b*c)", "2^3^4",
     "(2^3)^4"]).
law((member(T, [a ===> b, a^^b^^c, (a^^b)^^c, #a, #(#a), #(1), f(#), (a ===> b) ===> c]),
     text(T, S)), S, ["a===>b", "a^^b^^c", "(a^^b)^^c", "#a", "# (#a)", "#1", "f(#)", "(a===>b)===>c"]).
law((member(T, [1.0, 1.0e10, 1.5NaN, 1.0Inf, -1.0Inf, 1r3, -1r3, -5 rdiv 3, 0'a, `abc`,
     123456789012345678901234567890, 0.1, 1.0e100, 1.0e-10, 123456.789, -0.0, 1.0e15, 1.0e14,
     100000000000000.0, 1.0e22]), text(T, S)), S,
    ["1.0", "1.0e+10", "1.5NaN", "1.0Inf", "-1.0Inf", "1r3", "-1r3", "-5 rdiv 3", "97", "[97,98,99]",
     "123456789012345678901234567890", "0.1", "1.0e+100", "1.0e-10", "123456.789", "-0.0", "1.0e+15",
     "1.0e+14", "1.0e+14", "1.0e+22"]).
law((member(T, [t{x:"s", y:'Q r'}, a{b:1}, p{}, f(q{a:[1]})]), text(T, S)), S,
    ["t{x:\"s\",y:'Q r'}", "a{b:1}", "p{}", "f(q{a:[1]})"]).
law((member(T, ['\x01\', 'a\x7F\b', "\x02\"]), term_to_atom(T, A),
     with_output_to(string(S), writeq(T))), A-S,
    ['\'\\x1\\\''-"'\\x1\\'", '\'a\\x7F\\b\''-"'a\\x7F\\b'", '"\\x2\\"'-"\"\\x2\\\""]).
law((atom_codes(A, [0x200b]), term_to_atom(A, T), atom_codes(T, Cs)), Cs, [[39, 8203, 39]]).
% A hook for print/1 has no part in it.
law((member(T, [secret, f(secret)]), text(T, S)), S, ["secret", "f(secret)"]).
law((member(T, [secret, f(secret)]), with_output_to(string(S), print(T))), S, ["***", "f(***)"]).
% '$VAR'(N) is a variable's name for print/1 and writeq/1, but not here.
law((member(T, ['$VAR'(1), '$VAR'(27), '$VAR'(-1), '$VAR'(x), '$VAR'('Foo'), f('$VAR'(3), "s", 'x y')]),
     term_to_atom(T, A), term_string(T, S), with_output_to(string(W), writeq(T)),
     with_output_to(string(P), print(T)), with_output_to(string(C), write_canonical(T))), A/S/W/P/C,
    ['\'$VAR\'(1)'/"'$VAR'(1)"/"B"/"B"/"'$VAR'(1)", '\'$VAR\'(27)'/"'$VAR'(27)"/"B1"/"B1"/"'$VAR'(27)",
     '\'$VAR\'(-1)'/"'$VAR'(-1)"/"S_1"/"S_1"/"'$VAR'(-1)",
     '\'$VAR\'(x)'/"'$VAR'(x)"/"'$VAR'(x)"/"'$VAR'(x)"/"'$VAR'(x)",
     '\'$VAR\'(\'Foo\')'/"'$VAR'('Foo')"/"Foo"/"Foo"/"'$VAR'('Foo')",
     'f(\'$VAR\'(3),"s",\'x y\')'/"f('$VAR'(3),\"s\",'x y')"/"f(D,\"s\",'x y')"/"f(D,\"s\",'x y')"/"f('$VAR'(3),\"s\",'x y')"]).
% Variables are written so that the same ones are the same again.
law((T = f(A, B, A, [B|_]), text(T, S), sub_string(S, 0, 3, _, B0)), B0, ["f(_"]).
law((T = f(A, _, A), with_output_to(string(S), write_canonical(T))), S, ["f(A,_,A)"]).
law(with_output_to(string(S), write_canonical([_, _])), S, ["[_,_]"]).
law((T = [_|T0], T0 = [x|_], with_output_to(string(S), write_canonical(T))), S, ["[_,x|_]"]).
law((term_string(T, "f(X, g(Y, X), Z)"), term_string(T, S), term_string(U, S),
     ( T =@= U -> R = same ; R = other )), R, [same]).
% Long and deep terms.
grown(deep, N, T) :- nested(N, x, T).
grown(left, N, T) :- sums(N, left, 0, T).
grown(right, N, T) :- sums(N, right, 0, T).
grown(list, N, T) :- numlist(1, N, T).
nested(0, T, T) :- !.
nested(N, T0, T) :- N1 is N-1, nested(N1, f(T0), T).
sums(0, _, T, T) :- !.
sums(N, left, T0, T) :- N1 is N-1, sums(N1, left, T0+N, T).
sums(N, right, T0, T) :- N1 is N-1, sums(N1, right, N+T0, T).
law((member(K-N, [list-100000, deep-50000, left-20000, right-20000]), grown(K, N, T), term_to_atom(T, A),
     atom_length(A, Length), term_to_atom(U, A), ( T == U -> R = same ; R = other )), K-Length-R,
    [list-588896-same, deep-150001-same, left-108895-same, right-148893-same]).

% Options of write_term/2.
written(T, Options, S) :- with_output_to(string(S), write_term(T, Options)).
law((member(O, [[], [quoted(true)], [ignore_ops(true)], [quoted(true), ignore_ops(true)],
     [dotlists(true)], [brace_terms(true)], [spacing(next_argument)], [numbervars(true)],
     [max_depth(3)], [quoted(true), max_depth(5)], [no_lists(true)], [portray(true), numbervars(true)],
     [partial(true)], [priority(100)], [character_escapes(false), quoted(true)], [fullstop(true)],
     [fullstop(true), nl(true)], [variable_names(['Name'=V])]]),
     written(f('A b', [1, 2, 3, 4], {x, y}, a+b*c, '$VAR'(3), secret, "s\n", V),
     [variable_names(['X'=V])|O], S)), O-S,
    [[]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [quoted(true)]-"f('A b',[1,2,3,4],{x,y},a+b*c,'$VAR'(3),secret,\"s\\n\",X)",
     [ignore_ops(true)]-"f(A b,[1,2,3,4],{}(,(x,y)),+(a,*(b,c)),$VAR(3),secret,s\n,X)",
     [quoted(true), ignore_ops(true)]-"f('A b',[1,2,3,4],{}(','(x,y)),+(a,*(b,c)),'$VAR'(3),secret,\"s\\n\",X)",
     [dotlists(true)]-"f(A b,.(1,.(2,.(3,.(4,[])))),{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [brace_terms(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [spacing(next_argument)]-"f(A b, [1, 2, 3, 4], {x, y}, a+b*c, $VAR(3), secret, s\n, X)",
     [numbervars(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,D,secret,s\n,X)",
     [max_depth(3)]-"f(A b,[1|…],{…,…},a+ …* …,$VAR(3),secret,s\n,X)",
     [quoted(true), max_depth(5)]-"f('A b',[1,2,3|…],{x,y},a+b*c,'$VAR'(3),secret,\"s\\n\",X)",
     [no_lists(true)]-"f(A b,[|](1,[|](2,[|](3,[|](4,[])))),{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [portray(true), numbervars(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,D,***,s\n,X)",
     [partial(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [priority(100)]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X)",
     [character_escapes(false), quoted(true)]-"f('A b',[1,2,3,4],{x,y},a+b*c,'$VAR'(3),secret,\"s\n\",X)",
     [fullstop(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X). ",
     [fullstop(true), nl(true)]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,X).\n",
     [variable_names(['Name'=_])]-"f(A b,[1,2,3,4],{x,y},a+b*c,$VAR(3),secret,s\n,Name)"]).
law((member(P, [0, 199, 200, 499, 500, 699, 700, 999, 1200]), written(a+b, [priority(P)], S),
     written((a :- b), [priority(P)], S1), written(- 1, [priority(P)], S2)), P-S-S1-S2,
    [0-"(a+b)"-"(a:-b)"-"(- 1)", 199-"(a+b)"-"(a:-b)"-"(- 1)", 200-"(a+b)"-"(a:-b)"-"- 1",
     499-"(a+b)"-"(a:-b)"-"- 1", 500-"a+b"-"(a:-b)"-"- 1", 699-"a+b"-"(a:-b)"-"- 1",
     700-"a+b"-"(a:-b)"-"- 1", 999-"a+b"-"(a:-b)"-"- 1", 1200-"a+b"-"a:-b"-"- 1"]).
law((member(O, [foo, _, [_], [quoted(maybe)], [quoted(_)], [foo(1)], [foo], [priority(x)],
     [max_depth(x)], [variable_names(x)], [variable_names([x=y])], [variable_names([x=_])],
     [variable_names(['X'=_, 'X'=_])], [quoted(true)|_], [quoted(true)|x]]),
     catch(( written(f(x), O, _) -> R = yes ; R = no ), error(E, _), R = E)), O-R,
    [foo-type_error(list, foo), _-instantiation_error, [_]-instantiation_error,
     [quoted(maybe)]-type_error(bool, maybe), [quoted(_)]-instantiation_error, [foo(1)]-yes, [foo]-yes,
     [priority(x)]-type_error(integer, x), [max_depth(x)]-type_error(integer, x),
     [variable_names(x)]-type_error(list, x), [variable_names([x=y])]-domain_error(variable_name, x),
     [variable_names([x=_])]-domain_error(variable_name, x), [variable_names(['X'=_, 'X'=_])]-yes,
     [quoted(true)|_]-instantiation_error, [quoted(true)|x]-type_error(list, x)]).

:- initialization(( check_laws(writing), halt )).
