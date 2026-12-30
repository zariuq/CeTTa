% Locales, the numbers that format/2 writes with them, counting, flags, and the errors
% of arithmetic.
:- use_module(laws).
:- discontiguous law/3.

law((member(X,[a,"b",_,1,0.5,-1r2,18446744073709551616]),rational(X)),X,
    [1,-1r2,18446744073709551616]).
law(predicate_property(rational(_),foreign),ok,[ok]).

% The locale of the machine must not matter.
:- locale_create(L, "C", []), set_locale(L).
euro(L) :- locale_create(L, "C", [decimal_point(","), thousands_sep("."), grouping([repeat(3)])]).
in(Locale, Goal) :-
    current_locale(Old), setup_call_cleanup(set_locale(Locale), Goal, set_locale(Old)).
text(Format, Args, S) :- format(string(S), Format, Args).
in_euro(Format, Args, S) :- euro(L), in(L, text(Format, Args, S)).

law((euro(L), locale_property(L, decimal_point(P))), P, raises(type_error(atom, ","))).
law((euro(L), locale_property(L, thousands_sep(P))), P, raises(type_error(atom, ","))).
law((euro(L), locale_property(L, grouping(P))), P, raises(type_error(atom, ","))).
law((locale_create(L, "C", [decimal_point("")]), locale_property(L, decimal_point(P))), P,
    raises(type_error(atom, ""))).
law(locale_create(_, "C", [decimal_point(1.5)]), x, raises(type_error(atom, 1.5))).
law(locale_create(_, "C", [grouping(foo)]), x, raises(type_error(list, foo))).
law(locale_create(_, "C", [grouping([repeat(x)])]), x, raises(type_error(integer, x))).
law(locale_create(_, "C", foo), x, raises(type_error(list, foo))).
law(locale_create(_, "C", _), x, raises(instantiation_error)).
law(locale_create(_, nosuch_locale_name, []), x, raises(existence_error(locale, nosuch_locale_name))).
law(locale_create(_, 12, []), x, raises(type_error(locale, 12))).
law(locale_create(_, "C", [foo]), x, raises(type_error(locale_property, foo))).
law((locale_create(L, "C", [foo(1)]), locale_property(L, decimal_point(P))), P, ['.']).
law((locale_create(L, "C", [grouping([3, repeat(2)])]), locale_property(L, grouping(G))), G,
    [[3, repeat(2)]]).
law((member(G, [[0], [-3], [repeat(a)], [3|a], [_]]),
     catch(locale_create(_, "C", [grouping(G)]), error(E, _), true)), E,
    [domain_error(digit_group_size, 0), domain_error(digit_group_size, -3), type_error(integer, a),
     type_error(list, a), instantiation_error]).
% A group has any size.
law((locale_create(L, "C", [thousands_sep(','), grouping([3, repeat(200)])]), locale_property(L, grouping(G)),
     current_locale(Old), set_locale(L), N is 10**420, format(string(S), "~:d", [N]), set_locale(Old), split_string(S, ",", "", Ps), maplist(string_length, Ps, Ls)), G-Ls,
    [[3, repeat(200)]-[18, 200, 200, 3]]).
law((locale_create(L, "C", [grouping([5000000000, 1180591620717411303424])]), locale_property(L, grouping(G))), G,
    [[5000000000, 1180591620717411303424]]).
law((current_locale(L), locale_create(M, L, [decimal_point('/')]), M \== L, set_locale(M), current_locale(N),
     N == M, set_locale(L)), x, [x]).
law(set_locale(nosuch), x, raises(existence_error(locale, nosuch))).
law(set_locale(_), x, raises(instantiation_error)).
law((locale_create(_, "C", [alias(my_other_locale)]), locale_destroy(my_other_locale),
     locale_property(my_other_locale, decimal_point(_))), x, []).
law((locale_create(_, "C", [alias(my_locale), decimal_point(";")]),
     locale_property(my_locale, decimal_point(P))), P,
    raises(type_error(atom, ";"))).
law(locale_property(no_such_alias, decimal_point(_)), x, []).
law((euro(L), locale_create(M, L, [thousands_sep(" ")]), locale_property(M, decimal_point(P)),
     locale_property(M, thousands_sep(Q))), P/Q,
    raises(type_error(atom, ","))).
law((euro(L), in(L, (current_locale(M), locale_property(M, decimal_point(P))))), P,
    raises(type_error(atom, ","))).

law(in_euro("~:d", [1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~:d", [-1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~:d", [123], S), S, raises(type_error(atom, ","))).
law(in_euro("~:2d", [1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~D", [1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~2D", [1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~d", [1234567], S), S, raises(type_error(atom, ","))).
law(in_euro("~:2f", [1234567.891], S), S, raises(type_error(atom, ","))).
law(in_euro("~2f", [1234567.891], S), S, raises(type_error(atom, ","))).
law((locale_create(L, "C", [thousands_sep(" "), grouping([2, 3, repeat(1)])]),
     in(L, text("~:d", [123456789], S))), S,
    raises(type_error(atom, " "))).
law((locale_create(L, "C", [thousands_sep(" "), grouping([2, 3])]), in(L, text("~:d", [123456789], S))), S,
    raises(type_error(atom, " "))).

law(text("~D", [1234567], S), S, ["1,234,567"]).
law(text("~2D", [1234567], S), S, ["12,345.67"]).
law(text("~2d", [5], S), S, ["0.05"]).
law(text("~2d", [-5], S), S, ["-0.05"]).
law(text("~0d", [5], S), S, ["5"]).
law(text("~d", [1r3], S), S, raises(format_argument_type(d, 1r3))).
law(text("~d", [foo], S), S, raises(type_error(evaluable, foo/0))).
law(text("~d", [1.0], S), S, raises(format_argument_type(d, 1.0))).
law(text("~a", [1], S), S, raises(format_argument_type(a, 1))).
law(text("~d", [], S), S, raises(format('not enough arguments'))).
law(text("~d", [1, 2], S), S, raises(format('too many arguments'))).
law(text("~", [1], S), S, raises(existence_error(format_character, '\0\'))).
law(text("~!", [1], S), S, raises(existence_error(format_character, !))).
law(text("~2f", [2], S), S, ["2.00"]).
law(text("~0f", [2.5], S), S, ["2"]).
law(text("~10f", [1r3], S), S, ["0.3333333333"]).
law(text("~30f", [1r3], S), S, ["0.333333333333333333333333333333"]).
law(text("~3e", [12345.678], S), S, ["1.235e+04"]).
law(text("~4g", [0.0001], S), S, ["0.0001"]).
law(text("~3f", [100000000000000000000000], S), S, ["100000000000000000000000.000"]).
law(text("~2f", [foo], S), S, raises(type_error(evaluable, foo/0))).
law(text("~2f", [1+1], S), S, ["2.00"]).
law(text("~8|abc~t~20|def", [], S), S, ["        abc         def"]).
law(text("~tabc~20|def", [], S), S, ["                 abcdef"]).
law(text("~`-t~30|", [], S), S, ["------------------------------"]).
law(text("~w~t~10+~w~t~10+~w", [a, bc, d], S), S, ["a         bc        d"]).
law(text("~t~w~10|~t~2f~12+", [abc, 3.14159], S), S, ["       abc        3.14"]).
law(text("~t~s~t~11|", [[0'a, 0'b, 0'c]], S), S, ["    abc    "]).
law(text("~q ~w ~p", ['A b', 'A b', 'A b'], S), S, ["'A b' A b 'A b'"]).
law(text("~8r ~16r ~8R ~16R", [100, 255, 100, 255], S), S, ["144 ff 144 FF"]).
law(text("~r", [10], S), S, ["12"]).
law(text("~37r", [10], S), S, raises(domain_error(radix, 37))).
law(text("~c~3c", [0'a, 0'b], S), S, ["abbb"]).
law(text("~i~w", [a, b], S), S, ["b"]).
law(text("~*c", [3, 0'x], S), S, ["xxx"]).
law(text("a~nb~2nc", [], S), S, ["a\nb\n\nc"]).
law(text("~~", [], S), S, ["~"]).
law(text("~e", [1], S), S, ["1.000000e+00"]).
law(text("~E ~2E", [1.5e30, 2r3], S), S, ["1.500000E+30 6.67E-01"]).
law(text("~G ~G", [1.5e30, 100000000], S), S, ["1.5E+30 1E+08"]).
law(text("~E ~e", [inf, inf], S), S, ["INF inf"]).
law(text("~k", [a+'B'], S), S, ["+(a,'B')"]).
law(text("~w", hello, S), S, ["hello"]).
law(text("no arguments", [], S), S, ["no arguments"]).
law(text("~w and ~w", [a|_], S), S, raises(type_error(list, [a|_]))).

% Counting has no largest integer, and tells when it is at its end.
first(N, Goal, X) :- findnsols(N, X, Goal, L), !, member(X, L).
ends(Goal, End) :- call_cleanup(Goal, D = true), ( D == true -> End = last ; End = more ).
law(between(1, 3, X), X, [1, 2, 3]).
law(between(3, 1, X), X, []).
law(first(2, between(-1, inf, X), X), X, [-1, 0]).
law(first(3, between(9223372036854775806, inf, X), X), X,
    [9223372036854775806, 9223372036854775807, 9223372036854775808]).
law(between(100000000000000000000, 100000000000000000002, X), X,
    [100000000000000000000, 100000000000000000001, 100000000000000000002]).
law(first(2, between(-9223372036854775809, 0, X), X), X,
    [-9223372036854775809, -9223372036854775808]).
law(between(1, 100000000000000000000, 7), x, [x]).
law(between(1, 3, 100000000000000000000), x, []).
law(between(1, infinite, 100000000000000000000), x, [x]).
law(ends(between(1, 2, X), End), X-End, [1-more, 2-last]).
law(ends(between(9223372036854775807, 9223372036854775808, X), End), X-End,
    [9223372036854775807-more, 9223372036854775808-last]).
law(ends(between(1, 3, 3), End), End, [last]).
law((dif(X, 2), between(1, 3, X)), x, [x, x]).
law((between(1, 2, X), between(X, 2, Y)), X-Y, [1-1, 1-2, 2-2]).
law(between(1, X, X), X, raises(instantiation_error)).
law(between(1.0, 3, X), X, raises(type_error(integer, 1.0))).
law(between(1, 7r2, X), X, raises(type_error(integer, 7r2))).
law(between(5, 3, a), x, raises(type_error(integer, a))).

% The binary64 literal is one below a power of two in decimal.
% Its rounded value and the exact integer literal are distinct.
law((A is round(9223372036854775807.000000), B is integer(9223372036854775807.000000),
     C is round(9223372036854774784.000000), D is round(9223372036854775807)),
    [A,B,C,D], [[9223372036854775808,9223372036854775808,9223372036854774784,9223372036854775807]]).

% The number after another one. The second is only looked at if the first is
% open.
law(succ(3, X), X, [4]).
law(succ(X, 4), X, [3]).
law(succ(_, 0), x, []).
law(succ(0, abc), x, []).
law(succ(0, -1), x, []).
law(succ(9223372036854775807, X), X, [9223372036854775808]).
law(succ(X, 9223372036854775808), X, [9223372036854775807]).
law(succ(_, _), x, raises(instantiation_error)).
law(succ(a, b), x, raises(type_error(integer, a))).
law(succ(_, b), x, raises(type_error(integer, b))).
law(succ(-1, _), x, raises(domain_error(not_less_than_zero, -1))).
law(succ(_, -1), x, raises(domain_error(not_less_than_zero, -1))).
law((dif(X, 4), succ(3, X)), x, []).
law(plus(1, 2, X), X, [3]).
law(plus(1, X, 3), X, [2]).
law(plus(X, 2, 3), X, [1]).
law(plus(1, 2, 4), x, []).
law(plus(X, -1, 9223372036854775807), X, [9223372036854775808]).
law(plus(X, X, 2), X, raises(instantiation_error)).
law(plus(_, _, a), x, raises(type_error(integer, a))).
law(plus(1.0, 2, _), x, raises(type_error(integer, 1.0))).

% A flag belongs to the name and arity of its key. An atom is a value, any
% other term is an expression.
law((flag(count, _, 5), flag(count, X, X+1), flag(count, Y, Y)), X-Y, [5-6]).
law((flag(key(a), _, 1), flag(key(b), X, 2), flag(key(a, b), Y, 3), flag(key, Z, 4)), [X, Y, Z], [[1, 0, 0]]).
law((flag(nullary(), _, 1), flag(nullary, X, 2), flag(nullary(), Y, 3)), X-Y, [0-1]).
law((flag(1, _, 7), flag('1', X, 8), flag(1, Y, 9)), X-Y, [0-7]).
law((flag(value, _, pi), flag(value, X, 1.5), flag(value, Y, Y)), X-Y, [pi-1.5]).
law((flag(kept, _, 3), \+ flag(kept, 4, 5), flag(kept, X, X)), X, [3]).
law((flag(kept, _, 3), catch(flag(kept, _, 1 rdiv 3), error(E, _), true), flag(kept, X, X)), E-X,
    [type_error(flag_value, 1r3)-3]).
law((flag(kept, _, 2**70), flag(kept, X, X+1), flag(kept, Y, 3)), X-Y, [1180591620717411303424-1180591620717411303425]).
law(flag(_, _, 1), x, raises(instantiation_error)).
law(flag("key", _, 1), x, raises(type_error(key, "key"))).

% An error in what a function was given names the function, and one in the expression or
% in its result names the goal that evaluates.
failing(Expression, Error/Where) :-
    catch(( _ is Expression, Error = none ), error(Error, context(Where, _)), true).
law((member(T, [1/0, 1.0/0, 0/0, 1//0, 1 mod 0, 1 rem 0, 1 div 0, 1 rdiv 0, 0** -1, 0.0** -1, 2** -1,
     0^(-1), 2^(-1)]), failing(T, R)), T-R,
    [1/0-evaluation_error(zero_divisor)/((/)/2), 1.0/0-evaluation_error(zero_divisor)/((/)/2),
     0/0-evaluation_error(zero_divisor)/((/)/2), 1//0-evaluation_error(zero_divisor)/((//)/2),
     1 mod 0-evaluation_error(zero_divisor)/((mod)/2), 1 rem 0-evaluation_error(zero_divisor)/((rem)/2),
     1 div 0-evaluation_error(zero_divisor)/((div)/2), 1 rdiv 0-evaluation_error(zero_divisor)/((/)/2),
     0** -1-evaluation_error(zero_divisor)/((**)/2), 0.0** -1-evaluation_error(zero_divisor)/((**)/2),
     2** -1-none/_, 0^ -1-evaluation_error(zero_divisor)/((**)/2), 2^ -1-none/_]).
law((member(T, [1.5 mod 2, 1 mod 1.5, 1.5//2, 1.5>>1, 1<<1.5, 1.5/\1, 1\/1.5, 1 xor 1.5, \ 1.5,
     gcd(1.5, 2), msb(1.5), msb(-1), msb(0), lsb(0), popcount(-1), popcount(1.5), getbit(1.5, 1),
     getbit(5, -1), numerator(1.5), denominator(1.5), powm(2, 3, 0), powm(2.0, 3, 5), cmpflags,
     random(0), random(1.5)]), failing(T, R)), T-R,
    [1.5 mod 2-type_error(integer, 1.5)/((mod)/2), 1 mod 1.5-type_error(integer, 1.5)/((mod)/2),
     1.5//2-type_error(integer, 1.5)/((//)/2), 1.5>>1-type_error(integer, 1.5)/((>>)/2),
     1<<1.5-type_error(integer, 1.5)/((<<)/2), 1.5/\1-type_error(integer, 1.5)/((/\)/2),
     1\/1.5-type_error(integer, 1.5)/((\/)/2), 1 xor 1.5-type_error(integer, 1.5)/((xor)/2),
     \1.5-type_error(integer, 1.5)/((\)/1), gcd(1.5, 2)-type_error(integer, 1.5)/(gcd/2),
     msb(1.5)-type_error(integer, 1.5)/(msb/1), msb(-1)-domain_error(not_less_than_one, -1)/(msb/1),
     msb(0)-domain_error(not_less_than_one, 0)/(msb/1),
     lsb(0)-domain_error(not_less_than_one, 0)/(lsb/1),
     popcount(-1)-domain_error(not_less_than_zero, -1)/(popcount/1),
     popcount(1.5)-type_error(integer, 1.5)/(popcount/1),
     getbit(1.5, 1)-type_error(integer, 1.5)/(bit/2),
     getbit(5, -1)-domain_error(not_less_than_zero, -1)/(bit/2),
     numerator(1.5)-type_error(rational, 1.5)/(numerator/1),
     denominator(1.5)-type_error(rational, 1.5)/(denominator/1),
     powm(2, 3, 0)-domain_error(not_less_than_one, 0)/(powm/3),
     powm(2.0, 3, 5)-type_error(integer, 2.0)/(powm/3),
     cmpflags-type_error(evaluable, cmpflags/0)/(system:(is)/2),
     random(0)-domain_error(not_less_than_one, 0)/(random/1),
     random(1.5)-type_error(integer, 1.5)/(random/1)]).
law((member(T, [sqrt(-1), log(0), log(-1), log(0.0), log2(-1), acos(2), asin(-2), acosh(0.5), atanh(1),
     atanh(2), 1.0e200*1.0e200, 2.0**5000, exp(1000), integer(inf), integer(nan), inf-inf, 0.0/0,
     atan2(0, 0), atan(0, 0), lgamma(0), nexttoward(1, a)]), failing(T, R)), T-R,
    [sqrt(-1)-evaluation_error(undefined)/(system:(is)/2),
     log(0)-evaluation_error(float_overflow)/(system:(is)/2),
     log(-1)-evaluation_error(undefined)/(system:(is)/2),
     log(0.0)-evaluation_error(float_overflow)/(system:(is)/2),
     log2(-1)-type_error(evaluable, log2/1)/(system:(is)/2),
     acos(2)-evaluation_error(undefined)/(system:(is)/2),
     asin(-2)-evaluation_error(undefined)/(system:(is)/2),
     acosh(0.5)-evaluation_error(undefined)/(system:(is)/2),
     atanh(1)-evaluation_error(float_overflow)/(system:(is)/2),
     atanh(2)-evaluation_error(undefined)/(system:(is)/2),
     1.0e+200*1.0e+200-evaluation_error(float_overflow)/(system:(is)/2),
     2.0**5000-evaluation_error(float_overflow)/(system:(is)/2),
     exp(1000)-evaluation_error(float_overflow)/(system:(is)/2), integer(inf)-none/_,
     integer(nan)-none/_, inf-inf-evaluation_error(undefined)/(system:(is)/2),
     0.0/0-evaluation_error(undefined)/(system:(is)/2), atan2(0, 0)-none/_, atan(0, 0)-none/_,
     lgamma(0)-evaluation_error(float_overflow)/(system:(is)/2),
     nexttoward(1, a)-type_error(evaluable, a/0)/(system:(is)/2)]).
law((member(T, [_, _+1, foo, foo+1, foo(1), foo(1, 2), "ab", "ab"+1, [], [1, 2], [_], [a], 1+(2/0),
     sqrt(1/0), max(1, a), min(_, 1), abs(b), "", 'a', [1|2]]), failing(T, R)), T-R,
    [_-instantiation_error/(system:(is)/2), _+1-instantiation_error/(system:(is)/2),
     foo-type_error(evaluable, foo/0)/(system:(is)/2),
     foo+1-type_error(evaluable, foo/0)/(system:(is)/2),
     foo(1)-type_error(evaluable, foo/1)/(system:(is)/2),
     foo(1, 2)-type_error(evaluable, foo/2)/(system:(is)/2),
     "ab"-type_error(character, "ab")/(system:(is)/2),
     "ab"+1-type_error(character, "ab")/(system:(is)/2), []-type_error(evaluable, [])/(system:(is)/2),
     [1, 2]-type_error(character, [1, 2])/(system:(is)/2), [_]-instantiation_error/(system:(is)/2),
     [a]-none/_, 1+2/0-evaluation_error(zero_divisor)/((/)/2),
     sqrt(1/0)-evaluation_error(zero_divisor)/((/)/2),
     max(1, a)-type_error(evaluable, a/0)/(system:(is)/2),
     min(_, 1)-instantiation_error/(system:(is)/2), abs(b)-type_error(evaluable, b/0)/(system:(is)/2),
     ""-type_error(character, "")/(system:(is)/2), a-type_error(evaluable, a/0)/(system:(is)/2),
     [1|2]-type_error(character, [1|2])/(system:(is)/2)]).
law((member(G, [1 =:= 1/0, 1 < foo, 1 > _, 1 =< 1 mod 0, 1 >= "ab", 1 =\= 1.5//2, succ(X, 0),
     succ(a, X), succ(-1, X), succ(X, _), plus(1, a, X), plus(1, X, _)]),
     catch(( G, E = none ), error(E, context(C, _)), true)), G-E/C,
    [(1=:=1/0)-evaluation_error(zero_divisor)/((/)/2),
     (1<foo)-type_error(evaluable, foo/0)/(system:(<)/2), (1>_)-instantiation_error/(system:(>)/2),
     (1=<1 mod 0)-evaluation_error(zero_divisor)/((mod)/2),
     (1>="ab")-type_error(character, "ab")/(system:(>=)/2),
     (1=\=1.5//2)-type_error(integer, 1.5)/((//)/2), succ(a, _)-type_error(integer, a)/(system:succ/2),
     succ(-1, _)-domain_error(not_less_than_zero, -1)/(system:succ/2),
     succ(_, _)-instantiation_error/(system:succ/2),
     plus(1, a, _)-type_error(integer, a)/(system:plus/3),
     plus(1, _, _)-instantiation_error/(system:plus/3)]).

% What becomes of a number that is too large for a float, or too small.
reading(Overflow, Goal, R) :-
    current_prolog_flag(float_overflow, Old),
    setup_call_cleanup(set_prolog_flag(float_overflow, Overflow),
                       catch(( Goal -> R = Goal ; R = no ), error(R, _), true),
                       set_prolog_flag(float_overflow, Old)).
large(atom_number('1e400', _)).
large(atom_number('-1e400', _)).
large(term_to_atom(_, '1e400')).
large(term_to_atom(_, '- 1e400')).
large(number_codes(_, "1e400")).
large(atom_to_term('f(1.0e999)', _, _)).
large(term_string(_, "1.0Inf")).
large(number_string(_, "1e400")).
large(atom_number('1e-400', _)).
large(term_to_atom(_, '1e-400')).
large(atom_number('1.5NaN', _)).
large(atom_number(inf, _)).
large(_ is 1e300*1e300).
large(two_terms(_, _)).
two_terms(X, Y) :-
    open_string("f(1e400). behind. ", S), catch(read(S, X), error(syntax_error(_), _), X = refused),
    read(S, Y), close(S).
law((large(G), reading(error, G, R)), R,
    [no, no, syntax_error(float_overflow), syntax_error(float_overflow), syntax_error(float_overflow),
     syntax_error(float_overflow), term_string(1.0Inf, "1.0Inf"), no, atom_number('1e-400', 0.0),
     term_to_atom(0.0, '1e-400'), atom_number('1.5NaN', 1.5NaN), no, evaluation_error(float_overflow),
     two_terms(refused, behind)]).
law((large(G), reading(infinity, G, R)), R,
    [atom_number('1e400', 1.0Inf), atom_number('-1e400', -1.0Inf), term_to_atom(1.0Inf, '1e400'),
     term_to_atom(- 1.0Inf, '- 1e400'), number_codes(1.0Inf, "1e400"),
     atom_to_term('f(1.0e999)', f(1.0Inf), []), term_string(1.0Inf, "1.0Inf"),
     number_string(1.0Inf, "1e400"), atom_number('1e-400', 0.0), term_to_atom(0.0, '1e-400'),
     atom_number('1.5NaN', 1.5NaN), no, 1.0Inf is 1.0e+300*1.0e+300, two_terms(f(1.0Inf), behind)]).

% Signed fractional zeros and bounds under a local rounding direction.
law(( member(X,[-0.0,-1.0,0.0,1.0]), R is float_fractional_part(X) ),
    R, [-0.0,-0.0,0.0,0.0]).
law(( member(X,[-8.0**1r3, -8.0**2r3, -8.0**(-1r3), 0.125**1r3, 0.125**(-1r3)]),
      Lo is roundtoward(X,to_negative), Hi is roundtoward(X,to_positive), Y is round(X*8)/8,
      Lo =< Y, Y =< Hi, Lo < Hi ), X,
    [-8.0**1r3, -8.0**2r3, -8.0**(-1r3), 0.125**1r3, 0.125**(-1r3)]).
law(( member(X,[pi,e]), U is roundtoward(X,to_positive), N is X,
      L is roundtoward(X,to_negative), L =:= N, N < U ), X, [pi,e]).
law(( A is roundtoward(1.0/3,to_negative), B is roundtoward(1.0/3,to_positive),
      C is roundtoward(roundtoward(1.0/3,to_negative),to_positive),
      D is roundtoward(roundtoward(1.0/3,to_positive),to_negative),
      A == C, B == D, A < B ), x, [x]).
law(( current_prolog_flag(float_overflow,Old),
      setup_call_cleanup(set_prolog_flag(float_overflow,infinity),
                         ( N is 1<<1024, current_prolog_flag(float_max,Max),
                           Max is roundtoward(float(N-1),to_zero),
                           1.0Inf is roundtoward(float(N),to_zero),
                           -1.0Inf is roundtoward(float(-N),to_positive) ),
                         set_prolog_flag(float_overflow,Old)) ), x, [x]).

:- initialization(( check_laws(numbers), halt )).
