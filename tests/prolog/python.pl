% Calls to Python: what a program sees of its objects, and Python of a term.
:- use_module(laws).
:- discontiguous law/3.
:- use_module(library(janus)).

:- dynamic kept/1.

value(Text, Value) :- value(Text, Value, []).
value(Text, Value, Options) :- py_call(eval(Text, _{}), Value, Options).
shown(Term, Text) :- py_call(repr(Term), Text).
object(Text, Object) :- value(Text, Object, [py_object(true)]).
% GOAL raises an exception of this class in Python.
raised(Goal, Class) :- catch(( Goal, fail ), error(python_error(Class, Object), _), py_is_object(Object)).

% Results.
law(value("None", X), X, [@(none)]).
law(value("[True, False]", X), X, [[@(true), @(false)]]).
law(value("[7, -2**63, 2**63, 10**20]", X), X, [[7, -9223372036854775808, 9223372036854775808, 100000000000000000000]]).
law(value("[1.5, -0.0, 1e100]", X), X, [[1.5, -0.0, 1.0e100]]).
law((value("[float('inf'), float('-inf'), float('nan')]", [X, Y, Z]), A is X + Y, Z =\= Z), A, raises(evaluation_error(undefined))).
law(value("'abc'", X), X, [abc]).
law(value("'a\\x00b é😀'", X), X, ['a\0\b é😀']).
law(value("''", X), X, ['']).
law(value("'abc'", X, [py_string_as(string)]), X, ["abc"]).
law(value("['abc', ('x',)]", X, [py_string_as(string)]), X, [["abc", -("x")]]).
law(value("(1, 'a')", X), X, [1-a]).
law(value("[(1,), (1, 2, 3)]", X), X, [[-(1), -(1, 2, 3)]]).
law((value("()", X), compound_name_arity(X, N, A)), N/A, [(-)/0]).
law(value("{'b': 1, 'a': [2], 3: {'c': None}}", X), X, [py{3: py{c: @(none)}, a: [2], b: 1}]).
law(value("{'a': 'b'}", X, [py_string_as(string)]), X, [py{a: "b"}]).
law(value("{}", X), X, [py{}]).
law(value("{True: 1}", X), X, [py{1: 1}]).
law(value("{'a': 1, (1, 2): 'x'}", X), X, [{a: 1, (1-2): x}]).
law(value("{'a': 1, 'b': {'c': 2}}", X, [py_dict_as({})]), X, [{a: 1, b: {c: 2}}]).
law(value("{2**60: 1}", X), X, [{1152921504606846976: 1}]).
law((value("{3, 1, 2}", py_set(L)), msort(L, X)), X, [[1, 2, 3]]).
law(value("set()", X), X, [py_set([])]).
law(value("range(3)", X), X, [[0, 1, 2]]).
law(value("(x * x for x in [1, 2, 3])", X), X, [[1, 4, 9]]).
law(value("zip([1, 2], 'ab')", X), X, [[1-a, 2-b]]).
law(value("b'ab'", X), X, [[97, 98]]).
law(value("__import__('collections').deque([1, 2])", X), X, [[1, 2]]).
law(value("__import__('fractions').Fraction(1, 3)", X), X, [1r3]).
law(value("__import__('fractions').Fraction(4, 2)", X), X, [2]).
law(value("__import__('enum').Enum('E', 'a b').b", X), X, [b]).
law(value("__import__('enum').IntEnum('E', 'a b').b", X), X, [2]).
law(value("[type('S', (str,), {})('s'), type('I', (int,), {})(5), type('L', (list,), {})([1])]", X), X, [[s, 5, [1]]]).
law((member(T, ["object()", "int", "1j", "frozenset()", "{'a': 1}.keys()", "__import__('types').MappingProxyType({})"]),
     \+ ( value(T, X), py_is_object(X) )), T, []).
law((value("list(range(100000))", L), sum_list(L, X)), X, [4999950000]).

% An object stays one if the program asks for it.
law((member(T, ["[1]", "{'a': 1}", "{1}", "range(3)", "type('I', (int,), {})(5)"]), \+ ( object(T, X), py_is_object(X) )), T, []).
law(object("(1, None, 'a')", X), X, [-(1, @(none), a)]).
law((object("([1], 2)", X-Y), py_is_object(X)), Y, [2]).
law((object("[3, 4]", X), py_call(X:index(4), Y), py_call(X, Z)), Y/Z, [1/[3, 4]]).
law((object("[1]", X), py_call(X:append(2)), py_call(X, Y)), Y, [[1, 2]]).
law((object("[1]", X), py_call(id(X), A), copy_term(X, Y), py_call(id(Y), B), A == B, X == Y), x, [x]).
law((object("[5]", X), assertz(kept(X)), kept(Y), py_call(Y, Z), retractall(kept(_))), Z, [[5]]).
law((object("[5]", X), findall(X, member(_, [a, b]), [A, B]), A == B, py_call(B:pop(), Y)), Y, [5]).
law((object("[1]", X), blob(X, T)), T, [py]).
law((object("[1]", X), ( member(G, [atomic(X), ground(X), nonvar(X), py_is_object(X)]), \+ G ; member(G, [atom(X), compound(X), number(X), string(X), is_list(X)]), G )), x, []).
law((member(X, [a, 1, "s", f(x), [], _]), py_is_object(X)), x, []).

% Arguments.
law(shown([a, "b", 1, 2.5, 2r3], X), X, ['[\'a\', \'b\', 1, 2.5, Fraction(2, 3)]']).
law(shown([@(none), @(true), @(false), true, none], X), X, ['[None, True, False, \'true\', \'none\']']).
law(shown(['é😀', '', '[]', [], {}], X), X, ['[\'é😀\', \'\', \'[]\', [], \'{}\']']).
law(shown('a\0\b', X), X, ['\'a\\x00b\'']).
law(shown([1-2, -(1), -(a, b, c), 1-2-3], X), X, ['[(1, 2), (1,), (\'a\', \'b\', \'c\'), ((1, 2), 3)]']).
law((compound_name_arity(T, -, 0), shown(T, X)), X, ['()']).
law(shown({a: 1, "b c": [2], 3: {d: e}}, X), X, ['{\'a\': 1, \'b c\': [2], 3: {\'d\': \'e\'}}']).
law(shown(_{a: 1, b: [x]}, X), X, ['{\'a\': 1, \'b\': [\'x\']}']).
law(shown(_{}, X), X, ['{}']).
law(shown(py_set([1, 1]), X), X, ['{1}']).
law(shown([100000000000000000000, -9223372036854775809], X), X, ['[100000000000000000000, -9223372036854775809]']).
law(shown(string(abc), X), X, ['\'abc\'']).
law(shown(string([0'a]), X), X, ['\'a\'']).
law(shown([#(1.5), #("s"), #(f('A b')), #([a, b]), #(1+2)], X), X, ['[\'1.5\', \'s\', "f(\'A b\')", \'ab\', \'+(1,2)\']']).
law(shown(eval(math:sqrt(4)), X), X, ['2.0']).
law((numlist(1, 100000, L), py_call(sum(L), X)), X, [5000050000]).

% Calls.
law(py_call(math:sqrt(4), X), X, [2.0]).
law((py_call(math:pi, X), Y is truncate(X * 100)), Y, [314]).
law(py_call(len("abc"), X), X, [3]).
law(py_call(builtins:max(1, 3, 2), X), X, [3]).
law(py_call(str(abc):upper():lower(), X), X, [abc]).
law(py_call(os:path:join(a, b), X), X, ['a/b']).
law(py_call('os.path':join(a, b), X), X, ['a/b']).
law((py_call(math, X), py_call(X:floor(1.5), Y)), Y, [1]).
law(py_call(sorted([3, 1, 2], reverse= @(true)), X), X, [[3, 2, 1]]).
law(py_call(int("ff", base=16), X), X, [255]).
law(py_call(dict(b=1, a=x), X), X, [py{a: x, b: 1}]).
law(py_call(builtins:str:format("{} {k}", a, k=1), X), X, ['a 1']).
law(py_call(json:loads("{\"a\": [1, null, {\"b\": true}]}"), X), X, [py{a: [1, @(none), py{b: @(true)}]}]).
law((value("1", 1), \+ value("1", 1.0), \+ value("'a'", "a"), value("(1, [2, 3])", 1-[X|_])), X, [2]).

% Errors.
law(raised(value("1/0", _), C), C, ['ZeroDivisionError']).
law((catch(value("int('x')", _), error(python_error(C, E), _), true), py_call(type(E):'__name__', N), py_call(str(E), W)), [C, N, W],
    [['ValueError', 'ValueError', 'invalid literal for int() with base 10: \'x\'']]).
law(raised(py_call(no_such_module:f(), _), C), C, ['ModuleNotFoundError']).
law(raised(py_call(math:no_such_name, _), C), C, ['AttributeError']).
law(raised(py_call(math:sqrt(a), _), C), C, ['TypeError']).
law(raised(shown(py_set([[1]]), _), C), C, ['TypeError']).
law(shown([[1]:x], _), x, raises(domain_error(py_term, [1]:x))).
law(shown(_, _), x, raises(instantiation_error)).
law(shown([_], _), x, raises(instantiation_error)).
law(shown(f(x), _), x, raises(domain_error(py_term, f(x)))).
law(shown([a|b], _), x, raises(domain_error(py_term, [a|b]))).
law(shown(@(foo), _), x, raises(domain_error(py_constant, @(foo)))).
law(shown({a}, _), x, raises(type_error(py_key_value, a))).
law(shown({a: 1, b}, _), x, raises(type_error(py_key_value, b))).
law(shown(string(1), _), x, raises(type_error(string, 1))).
law(py_call(dict(a=1, b), _), x, raises(domain_error(py_keyword_arg, b))).
law(py_call(_, _), x, raises(instantiation_error)).
law(py_call(math:_, _), x, raises(instantiation_error)).
law(py_call(12, _), x, raises(type_error(py_callable, 12))).
law(py_call("math":sqrt(4), _), x, raises(type_error(py_callable, "math"))).
law(py_call(no_such_function(1), _), x, raises(existence_error(python_builtin, no_such_function))).
law(value("1", _, foo), x, raises(type_error(list, foo))).
law(value("1", _, [py_object(foo)]), x, raises(type_error(bool, foo))).
law(value("1", _, [py_string_as(foo)]), x, raises(domain_error(py_string_as, foo))).
law(value("1", _, [py_dict_as(foo)]), x, raises(domain_error(py_dict_as, foo))).
law(value("[1]", X, [no_such_option(1)]), X, [[1]]).
% A module from its text, which is there as long as the text stays the same.
:- py_module(dogs, "
class Dog:
    kind = 'canine'
    def __init__(self, name): self.name = name; self.tricks = []
    def add(self, trick): self.tricks.append(trick)
    def __repr__(self): return 'Dog ' + self.name
class Poodle(Dog): pass
def squares(a, b):
    for i in range(a, b): yield i * i
def broken(n):
    for i in range(n): yield i
    raise ValueError('the end')
def fails(n): return 1 / n if n == 0 else fails(n - 1)
def given(*args, **names): return (args, names)
count = 1
").
dog(Name, Dog) :- py_call(dogs:'Dog'(Name), Dog).

% Modules under another name.
law((py_import(bisect, [as(b1)]), py_setattr(b1, mark, 7), py_call(bisect:mark, X)), X, [7]).
law((py_import(bisect, [as(b1)]), py_import(math, [as(b1)])), x, raises(permission_error(import_as, py_module, b1))).
law((py_import(bisect, [as(b2)]), py_iter(b2:'__name__', X), !), X, [b]).
law((py_import('os.path', []), py_call(path:join(a, b), X)), X, ['a/b']).
law((py_import('xml.dom', [as(tree)]), py_call(tree:'__name__', X)), X, ['xml.dom']).
law((py_import(string, [as(texts)]), py_call(repr([eval(texts:digits), 1-eval(texts:digits), {a: eval(texts:digits)}]), X)), X,
    ['[\'0123456789\', (1, \'0123456789\'), {\'a\': \'0123456789\'}]']).
law((py_call(dogs:count, _), py_import(dogs, [])), x, raises(permission_error(import_as, py_module, dogs))).
law(raised(py_import(no_such_module, []), C), C, ['ModuleNotFoundError']).
law(py_import("math", []), x, raises(type_error(atom, "math"))).
law(py_import(math, [as(1)]), x, raises(type_error(atom, 1))).

law(py_call(dogs:'__name__', X), X, [dogs]).
law((py_module(one, "x = [1]"), py_setattr(one, x, 2), py_module(one, "x = [1]"), py_call(one:x, X)), X, [2]).
law((py_module(one, "x = 1\ny = 1"), py_module(one, 'x = 2'), py_call(one:x, X)), X, [2]).
law((py_module(one, "y = 1"), py_module(one, "x = 2"), raised(py_call(one:y, _), C)), C, ['AttributeError']).
law((py_module(one, "x = 1"), raised(py_module(one, "x = 2\n1/0"), C), py_call(one:x, X)), C-X, ['ZeroDivisionError'-1]).
law((raised(py_module(four, "x = 1/0"), C), \+ py_module_exists(four)), C, ['ZeroDivisionError']).
law(raised(py_module(four, "x ="), C), C, ['SyntaxError']).
law(raised(py_module(four, 4), C), C, ['TypeError']).
law(py_module(_, "x = 0"), x, raises(instantiation_error)).
law(py_module(four, f(x)), x, raises(domain_error(py_term, f(x)))).

% The values of an iterator.
law(py_iter(range(1, 4), X), X, [1, 2, 3]).
law(py_iter(dogs:squares(1, 5), X), X, [1, 4, 9, 16]).
law(py_iter(dogs:squares(1, 5), 9), x, [x]).
law(py_iter(dogs:squares(1, 5), 10), x, []).
law(py_iter(range(0), X), X, []).
law(py_iter(str(abc), X), X, [a, b, c]).
law(py_iter(str(abc), X, [py_string_as(string)]), X, ["a", "b", "c"]).
law((py_iter(eval("[[1], (2, [3])]", _{}), X, [py_object(true)]), ( X = Y-Z -> py_is_object(Z) ; py_is_object(X), Y = x )), Y, [x, 2]).
law((py_iter(range(100000000), X), X > 2, !), X, [3]).
law((findall(X, py_iter(range(100000), X), L), sum_list(L, S)), S, [4999950000]).
law((G = py_iter(range(3), X), findall(X-D, call_cleanup(G, D = last), L), L = [_, _, 2-last]), x, [x]).
law((catch(( py_iter(dogs:broken(5), X), X >= 2 ), _, fail) ; catch(py_call(abs(1)), _, true), X = x), X, [2, 3, 4, x]).
law((py_iter(range(2), X), py_iter(range(X), Y)), X-Y, [1-0]).
law(raised(py_iter(dogs, _), C), C, ['TypeError']).
law(raised(py_iter(dogs:nosuch, _), C), C, ['AttributeError']).
law(py_iter(_, _), x, raises(instantiation_error)).
law(py_iter(3, _), x, raises(type_error(py_callable, 3))).
law(py_iter(range(2), _, _), x, raises(instantiation_error)).
law(py_iter(range(2), _, foo), x, raises(type_error(list, foo))).

% Parts of modules and objects.
law((dog(rex, D), py_setattr(D, name, fido), py_call(D:name, X)), X, [fido]).
law((dog(rex, D), py_setattr(D, tricks, [1, "a"]), py_call(D:tricks, X)), X, [[1, a]]).
law((py_setattr(dogs, count, 3), py_call(dogs:count, X)), X, [3]).
law((py_setattr(dogs:'Dog', legs, 4), dog(rex, D), py_call(D:legs, X)), X, [4]).
law(raised(py_setattr(no_such_module, a, 1), C), C, ['ModuleNotFoundError']).
law(py_setattr(dogs, 1, 1), x, raises(type_error(atom, 1))).
law(py_setattr(dogs, _, 1), x, raises(instantiation_error)).
law(py_setattr(3, a, 1), x, raises(type_error(py_callable, 3))).
law(py_setattr(dogs, a, f(x)), x, raises(domain_error(py_term, f(x)))).
law(py_func(dogs, given(1, a="b"), X), X, [-(-(1), py{a: b})]).
law(py_func(dogs, given(1, a="b"), X, [py_string_as(string)]), X, [-(-(1), py{a: "b"})]).
law((py_func(dogs, 'Dog'(a), D, [py_object(true)]), py_dot(D, kind, X)), X, [canine]).
law((dog(a, D), py_dot(D, add(sit), X), py_dot(D, tricks, Y)), X/Y, [@(none)/[sit]]).
law((dog(a, D), py_dot(D, tricks, X, [py_object(true)]), py_is_object(X)), x, [x]).
law(py_func(dogs:'Dog', kind, _), x, raises(existence_error(python_builtin, :))).
law(py_dot(1, a, _), x, raises(type_error(py_callable, 1))).
law((dog(a, D), py_object_dict(D, X)), X, [py{name: a, tricks: []}]).
law((dog(a, D), py_obj_dict(D, X)), X, [py{name: a, tricks: []}]).
law((dog(a, D), py_object_dir(D, L), py_obj_dir(D, L), member(X, L), memberchk(X, [name, tricks, kind, add])), X, [name, tricks, kind, add]).
law((dog(a, D), member(X, [D, jt, "a", 1, 1.5, [1], 1-2, {a: 1}, py{a: 1}, @(none), @(true)]), py_type(X, T)), T,
    ['Dog', str, str, int, float, list, tuple, dict, dict, 'NoneType', bool]).
law((py_call(dogs:'Poodle'(a), D), member(T, [dogs:'Dog', dogs:'Poodle', object, builtins:object, int]), py_isinstance(D, T)), T,
    [dogs:'Dog', dogs:'Poodle', object, builtins:object]).
law((member(X-T, [1-int, a-str, "a"-str, [1]-list, (1-2)-tuple, 1-str, @(true)-int]), py_isinstance(X, T)), T, [int, str, str, list, tuple, int]).
law(raised(py_isinstance(1, nosuch), C), C, ['AttributeError']).
law((dog(a, D), member(N, [name, nosuch, add]), py_hasattr(D, N)), N, [name, add]).
law((member(N, [count, nosuch]), py_hasattr(dogs, N)), N, [count]).
law((py_hasattr(dogs, X), memberchk(X, [squares, broken, 'Dog'])), X, ['Dog', squares, broken]).
law(py_hasattr(1, no_such_name), x, []).
law(py_hasattr(dogs, 1), x, raises(type_error(atom, 1))).
law((member(M, [dogs, sys, json, no_such_module, 'os.path', 'os.no_such_module']), catch(py_module_exists(M), error(python_error(_, _), _), fail)), M,
    [dogs, sys, json, 'os.path']).
law(py_module_exists(_), x, raises(instantiation_error)).
law(py_module_exists("sys"), x, raises(type_error(atom, "sys"))).
law((py_with_gil(member(X, [1, 2])) ; py_with_gil(fail), X = 3), X, [1]).

% Dicts of Python, as dicts and in braces.
law((member(X, [py{a: 1}, _{}, {a: 1}, {a: 1, "b": 2, 3: 4}, py({}), py({a: 1})]), \+ py_is_dict(X)), x, []).
law((member(X, [{_: 1}, {a: _}]), py_is_dict(X)), x, []).
law(py_is_dict(a), x, raises(existence_error(matching_rule, janus:py_is_dict(a)))).
law((member(D, [py{b: 2, a: 1}, {b: 2, a: 1}, py({b: 2}), py{}]), keys(D, X)), X, [[a, b], [b, a], [b], []]).
law((member(D, [py{b: 2, a: 1}, {b: 2, a: 1}, py({b: 2}), py{}]), items(D, X)), X, [[a: 1, b: 2], [b: 2, a: 1], [b: 2], []]).
law(key(py{b: 2, a: 1}, X), X, [a, b]).
law(key(py{b: 2, a: 1}, a), x, [x]).
law((D = py{a: 1, b: py{c: 2, d: [3]}}, member(P, [a, [a], [b, c], [b, d], [], c, [b, e]]), values(D, P, X)), P-X,
    [a-1, [a]-1, [b, c]-2, [b, d]-[3], []-py{a: 1, b: py{c: 2, d: [3]}}]).
law((values(py{a: py{x: 1}, b: py{x: 2}}, [K, x], X)), K-X, [a-1, b-2]).
law((values({b: 1, a: 2}, a, X)), X, [2]).
law((values({"s": 3}, ["s"], X)), X, [3]).
law((values({a: 1, a: 2}, a, X)), X, [2]).
law(values(py{a: 1}, [a, b], _), x, raises(type_error(dict, 1))).
law(values(py{a: 1}, "a", _), x, raises(existence_error(matching_rule, janus:values(py{a: 1}, "a", _)))).
law(keys(foo, _), x, raises(existence_error(matching_rule, janus:keys(foo, _)))).
law(items(foo, _), x, raises(existence_error(matching_rule, janus:items(foo, _)))).
law(key(foo, _), x, raises(existence_error(matching_rule, janus:key(foo, _)))).

% Where Python looks for modules.
added(Goal, Where) :-
    py_lib_dirs(Before), Goal, py_lib_dirs(After),
    (   After = [X|Before] -> Y = first(X) ; append(Before, [X], After) -> Y = last(X) ; After == Before, Y = same   ),
    (   Y =.. [Side, Path], file_base_name(Path, Name) -> Where =.. [Side, Name] ; Where = Y   ).
law((py_lib_dirs(L), ( member(X, L), \+ atom(X) -> Y = X ; Y = atoms )), Y, [atoms]).
law(added(py_add_lib_dir('no/such/place'), X), X, [last(place)]).
law(added(py_add_lib_dir("no/such/first", first), X), X, [first(first)]).
law((py_add_lib_dir('no/such/one'), added(py_add_lib_dir('no/such/one', first), X)), X, [same]).
law((py_add_lib_dir('/usr/../usr/no_such_place'), py_lib_dirs(L), last(L, X)), X, ['/usr/no_such_place']).
law(py_add_lib_dir(_), x, raises(instantiation_error)).
law(py_add_lib_dir(a, middle), x, raises(type_error(oneof([first, last]), middle))).
law(py_add_lib_dir(library(no_such_place)), x, raises(existence_error(source_sink, library(no_such_place)))).
% As a directive it means a place beside the file.
:- py_add_lib_dir('../prolog').
:- dynamic beside/1.
:- py_lib_dirs(Places), last(Places, Place), assertz(beside(Place)).
law((beside(X), prolog_load_context(directory, _) -> Y = loading ; beside(X), file_base_name(X, Y)), Y, [prolog]).

% As Python prints.
printed(Goal, Text) :- with_output_to(string(Text), Goal).
law(printed(py_pp(py{a: 1, l: [1, 2, 3], size: 1000000}, [underscore_numbers(true), nl(false)]), X), X,
    ["{'a': 1, 'l': [1, 2, 3], 'size': 1_000_000}"]).
law(printed(py_pp([1, 2], [width(1), nl(false)]), X), X, ["[1,\n 2]"]).
law((dog(rex, D), printed(py_pp(1-D, [nl=false]), X)), X, ["(1, Dog rex)"]).
law(printed(py_pp([1], [nl(false), foo]), _), x, raises(domain_error(option, foo))).
law(raised(printed(py_pp([1], [nl(false), foo(1)]), _), C), C, ['TypeError']).

% What is said of an error, with the calls in Python that led to it.
said(Goal, Text) :-
    catch(( Goal, fail ), Error, true), phrase(prolog:translate_message(Error), Lines),
    printed(print_message_lines(current_output, '', Lines), Text).
law(said(py_call(dogs:nosuch), X), X, ["Python 'AttributeError':\n  module 'dogs' has no attribute 'nosuch'\n"]).
law(said(py_call(dogs:fails(1)), X), X,
    ["Python 'ZeroDivisionError':\n  division by zero\nPython stack:\n  File \"<string>\", line 13, in fails\n  File \"<string>\", line 13, in fails\n\n"]).
law((setup_call_cleanup(set_prolog_flag(py_backtrace_depth, 1), said(py_call(dogs:fails(1)), X), set_prolog_flag(py_backtrace_depth, 4))), X,
    ["Python 'ZeroDivisionError':\n  division by zero\nPython stack:\n  File \"<string>\", line 13, in fails\n\n"]).
law((catch(py_call(dogs:fails(1)), error(_, context(_, python_stack(S))), true), py_is_object(S)), x, [x]).
law((catch(py_call(int(x)), error(python_error(_, _), C), true), var(C)), x, [x]).

% Only the other side can complete the foreign wait. In either
% direction it must retain the identity of the same Python object.
law(( py_call(threading:'Event'(),Event,[py_object(true)]),
      thread_create(( thread_send_message(main,enter),py_call(Event:wait(3),R),
                      thread_send_message(main,reported(R)) ),T),
      thread_get_message(enter),garbage_collect,py_call(Event:set()),
      thread_join(T,true),thread_get_message(reported(X)) ),X,[@(true)]).
law(( py_call(threading:'Event'(),Event,[py_object(true)]),
      thread_create((thread_get_message(enter),py_call(Event:set())),T),
      thread_send_message(T,enter),py_call(Event:wait(3),Result),thread_join(T,true) ),
    Result,[@(true)]).
law(( py_call(threading:'Event'(),Event,[py_object(true)]),
      engine_create(_, (engine_fetch(A),thread_send_message(main,enter),py_call(Event:wait(3),V),
                        engine_yield(A-V),engine_fetch(B),engine_yield(B)),E),
      thread_create(engine_post(E,first,first- @(true)),T), thread_get_message(enter),
      thread_create((thread_send_message(main,trying),engine_post(E,second,second)),U),
      thread_get_message(trying),garbage_collect,py_call(Event:set()),
      thread_join(T,S), thread_join(U,R), engine_destroy(E) ), S-R,[true-true]).
law(( thread_create((py_call(str(abc):upper():lower(),X,[py_string_as(string)]),
                      thread_send_message(main,chained(X))),T),
      thread_join(T,true),thread_get_message(chained(Y)) ), Y,["abc"]).
law(( thread_create(raised(py_call(math:sqrt(-1)), 'ValueError'),T),thread_join(T,S) ),S,[true]).
law(( thread_create((py_call(dict(x=7),X),thread_send_message(main,dictionary(X))),T),
      thread_join(T,true),thread_get_message(dictionary(Y)) ), Y,[py{x:7}]).

:- initialization(( check_laws('calls to Python'), halt ), main).
