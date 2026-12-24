% Locales, and the numbers that format/2 writes with them.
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

:- initialization(( check_laws(numbers), halt )).
