% Locales, the numbers that format/2 writes with them, counting, and flags.
:- use_module(laws).
:- discontiguous law/3.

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
law((member(G, [[0], [200], [5000000000], [repeat(a)], [3|a], [_]]),
     catch(locale_create(_, "C", [grouping(G)]), error(E, _), true)), E,
    [domain_error(digit_group_size, 0), domain_error(digit_group_size, 200),
     representation_error(int(5000000000)), type_error(integer, a), type_error(list, a),
     instantiation_error]).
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
law((flag(kept, _, 3), catch(flag(kept, _, 2**70), error(E, _), true), flag(kept, X, X)), E-X,
    [representation_error(int64_t(1180591620717411303424))-3]).
law(flag(_, _, 1), x, raises(instantiation_error)).
law(flag("key", _, 1), x, raises(type_error(key, "key"))).

:- initialization(( check_laws(numbers), halt )).
