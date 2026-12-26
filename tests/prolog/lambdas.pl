% Lambda expressions: which arguments the parameters take and what the body gets, what a call copies and
% what it shares with its caller, what is no lambda, and what tools are told about the goal it calls.
:- use_module(laws).
:- use_module(library(yall)).
:- use_module(library(apply)).
:- use_module(library(lists)).

% The parameters take the first arguments, and the body gets the others.
law(call([X]>>(X = a), A), A, [a]).
law(call([X, Y]>>(Y = f(X)), 1, Z), Z, [f(1)]).
law(call([X]>>atom_concat(X), a, b, Z), Z, [ab]).
law(call([]>>atom_concat(a), b, Z), Z, [ab]).
law(call([X]>>succ(X), 3, Z), Z, [4]).
law(call([X]>>([Y]>>(Y = X)), 1, Z), Z, [1]).
law(call([f(X), [Y|_]]>>(Y = X), f(1), [Z, 2]), Z, [1]).
law(call([X, X]>>true, 1, Z), Z, [1]).
law(call([X, X]>>true, 1, 2), x, []).
law(call([a]>>true, b), x, []).
law(call([A, B, C, D, E, F]>>(F = [E, D, C, B, A]), 1, 2, 3, 4, 5, Z), Z, [[5, 4, 3, 2, 1]]).
law(maplist([X, Y]>>(Y is X*X), [1, 2, 3], L), L, [[1, 4, 9]]).
law(foldl([X, S0, S]>>(S is S0*10+X), [1, 2, 3], 0, Z), Z, [123]).
law(( numlist(1, 20000, L), foldl([X, S0, S]>>(S is S0+X), L, 0, Z) ), Z, [200010000]).
law([]>>true, x, [x]).
law([]>>member(X, [1, 2]), X, [_, _]).
law({X}/[]>>member(X, [1, 2]), X, [1, 2]).
law({X}/member(X, [1, 2]), X, [1, 2]).
law(call({X}/member(X), [1, 2]), X, [1, 2]).

% A call has a copy of the lambda. The variables that are declared free are the caller's.
law(maplist([X]>>(Y = X), [1, 2]), Y, [_]).
law(maplist({Y}/[X]>>(Y = X), [1, 1]), Y, [1]).
law(maplist({Y}/[X]>>(Y = X), [1, 2]), Y, []).
law(( maplist({Y}/[X, Z]>>(Z = X-Y), [1, 2], L), Y = b ), L, [[1-b, 2-b]]).
law(( maplist([X, Z]>>(Z = X-Y), [1, 2], L), Y = b ), L, [[1-_, 2-_]]).
law(( Y = b, maplist([X, Z]>>(Z = X-Y), [1, 2], L) ), L, [[1-b, 2-b]]).
law(( F = [X]>>(X = _), maplist(F, [1, 2]) ), F, [[A]>>(A=_)]).
law(( F = [X, Y]>>(Y = [X|_]), call(F, 1, A), call(F, 2, B) ), A-B, [[1|_]-[2|_]]).
law(call({X, Y}/[Z]>>(Z = X-Y), W), X-Y-W, [A-B-(A-B)]).
law({_}/(X = 1), X, [_]).
law(call({}/[X]>>(X = Y), A), A-Y, [_-_]).
law(( X = a, call({X}/atom_concat(X), b, Z) ), Z, [ab]).
law(call([X]>>({X}/[Y]>>(Y = f(X, _))), 1, Z), Z, [f(1, _)]).
law(( G = [X]>>(X = Y), Y = 1, call(G, Z) ), Z, [1]).

% The copy has no attributes, so no goal waits for its variables, and to share those that are declared
% wakes none.
law(( freeze(X, fail), call([Y]>>(Y = X), Z) ), Z, [_]).
law(( freeze(X, fail), G = [Y]>>(Y = X), call(G, 1) ), x, [x]).
law(( freeze(X, fail), call({X}/[Y]>>(Y = X), 1) ), x, []).
law(( put_attr(X, lambdas, 1), call({X}/[Y]>>get_attr(X, lambdas, Y), Z) ), Z, [1]).
law(( put_attr(X, lambdas, 1), call([Y]>>( attvar(X) -> Y = yes ; Y = no ), Z) ), Z, [no]).
law(( put_attr(X, lambdas, 1), call({X}/get_attr(X, lambdas), Z) ), Z, [1]).
law(( put_attr(X, lambdas, 1), call({_}/( attvar(X) -> Z = yes ; Z = no )) ), Z, [_]).
law(with_output_to(string(S), ( freeze(X, write(woken)),
    call({X}/[Y]>>(write(Y), X = Y, write(on)), 1) )), S, ["1wokenon"]).
law(with_output_to(string(S), ( freeze(X, write(woken)),
    call([Y]>>(write(one), Y = 1, write(two)), X) )), S, ["onewokentwo"]).

% A cut concerns the lambda alone.
law(( member(X, [1, 2]), call([Y]>>( member(Y, [a, b]), ! ), Z) ), X-Z, [1-a, 2-a]).
law(call([X, Y]>>( member(X, [1, 2]), member(Y, [a, b]) ), A, B), A-B, [1-a, 1-b, 2-a, 2-b]).
law(( member(X, [1, 2, 3]), \+ call([Y]>>(Y < 2), X) ), X, [2, 3]).

% The body belongs to the module of the lambda.
law(call([X]>>(lists:last([1, 2], X)), Z), Z, [2]).
law(call(lists:([X]>>last([1, 2], X)), Z), Z, [2]).
law(call([M]>>context_module(M), Z), Z, [user]).
law(call(lists:([M]>>context_module(M)), Z), Z, [lists]).

% What is no lambda.
law(call(_>>true, 1), x, raises(instantiation_error)).
law(call(foo>>true, 1), x, raises(type_error(list, foo))).
law(call([_|_]>>true, 1), x, raises(instantiation_error)).
law(call([_|a]>>true, 1), x, raises(type_error(list, [_|a]))).
law(call([_, _]>>true, 1), x, raises(domain_error(lambda_parameters, [_, _]>>(user:true)))).
law([_]>>true, x, raises(domain_error(lambda_parameters, [_]>>(user:true)))).
law(call(foo/[_]>>true, 1), x, raises(type_error(lambda_free, foo))).
law(call(_/[_]>>true, 1), x, raises(instantiation_error)).
law(foo/true, x, raises(type_error(lambda_free, foo))).
law(_/true, x, raises(instantiation_error)).
law(call([X]>>X, 1), x, raises(type_error(callable, 1))).
law(call([X]>>X, _), x, raises(instantiation_error)).
law(call([]>>_, 1), x, raises(instantiation_error)).
law(call([]>>1, a), x, raises(type_error(callable, 1))).
law(call([_]>>nowhere_defined, a), x, raises(existence_error(procedure, nowhere_defined/0))).
law(call([X]>>throw(X), ball), x, throws(ball)).
law(( member(T, [[]>>a, [_]>>a, [_|_]>>a, _>>a, a>>a, {_}/[_]>>a, {}/[_]>>a, {_,_}/[_]>>a, foo/[_]>>a,
     _/[_]>>a]), is_lambda(T) ), T, [[]>>a, [_]>>a, {_}/[_]>>a, {}/[_]>>a, {_, _}/[_]>>a]).
law(( member(T, [{_}/a, {}/a, _/a, foo/a, {_}/_, [_]>>_, [_]>>1, [_]>>[], [_]>>(m:a), [_]>>(m:_),
     [_]>>'>>'(a), '>>'([_], a, b), a, _, 1, [_]]), is_lambda(T) ), T,
    [{_}/a, {}/a, [_]>>(m:a), [_]>> >>(a), >>([_], a, b)]).

% The goal that a lambda calls with these arguments or with so many.
law(lambda_calls([X]>>foo(X), [a], G), G, [foo(a)]).
law(lambda_calls([X]>>foo(X), [a, b], G), G, [foo(a, b)]).
law(lambda_calls([X]>>foo(X), 3, G), G, [foo(_, _, _)]).
law(lambda_calls({Y}/[X]>>foo(X, Y), 1, G), Y-G, [A-foo(_, A)]).
law(lambda_calls({Y}/foo(X, Y), 1, G), X-Y-G, [_-A-foo(_, A, _)]).
law(lambda_calls([X]>>(m:foo(X)), 2, G), G, [m:foo(_, _)]).
law(lambda_calls([X]>>(foo(X), bar), 2, G), G, [','(foo(_), bar, _)]).
law(lambda_calls([X, X]>>foo(X), [a, b], G), G, []).
law(lambda_calls([]>>foo, G), G, [foo]).
law(lambda_calls('>>'([X], foo(X), a, b), G), G, [foo(a, b)]).
law(lambda_calls(/({X}, foo(X), a), G), X-G, [A-foo(A, a)]).
law(( member(L, [foo, foo(a), 1, a-b]), lambda_calls(L, 1, G) ), L-G, []).
law(( member(B, [1, "s", [], m:1]), lambda_calls([]>>B, [a], G) ), B-G, []).
law(( member(B, [_, m:_, m:n:_]), catch(lambda_calls([]>>B, [a], _), error(E, _), true) ), E,
    [instantiation_error, instantiation_error, instantiation_error]).
law(( member(More, [_, a, [a|_], [a|b], 1.0]),
     catch(lambda_calls([_]>>foo, More, _), error(E, _), true) ), E,
    [instantiation_error, type_error(list, a), instantiation_error, type_error(list, [a|b]),
     type_error(list, 1.0)]).
law(lambda_calls([_]>>foo, 0, _), x, raises(domain_error(lambda_parameters, [_]>>foo))).
law(lambda_calls([_]>>foo, _), x, raises(domain_error(lambda_parameters, [_]>>foo))).
law(lambda_calls([_]>>foo, -1, _), x, raises(domain_error(not_less_than_zero, -1))).
law(lambda_calls(_, 1, _), x, raises(instantiation_error)).
law(lambda_calls(_, _), x, []).
law(( put_attr(X, lambdas, 1), lambda_calls([Y]>>foo(X, Y), 1, foo(Z, _)),
     ( attvar(Z) -> A = yes ; A = no ) ), A, [no]).

% Tools that look for calls ask what a lambda calls.
law(prolog:called_by('>>'([X], foo(X), _), yall, user, L), L, [[foo(_)]]).
law(prolog:called_by('>>'([X], foo(X), a, b), yall, user, L), L, [[foo(a, b)]]).
law(prolog:called_by('>>'({Y}/[X], ( foo(X), bar(Y) ), a), yall, user, L), Y-L, [A-[(foo(a), bar(A))]]).
law(prolog:called_by('>>'([f(X)], m:foo(X), A), yall, user, L), A-L, [f(A)-[m:foo(A)]]).
law(prolog:called_by('/'({X}, foo(X), a), yall, user, L), X-L, [A-[foo(A, a)]]).
law(( member(G, [_, foo, [_]>>foo, '>>'([_], _, a), '>>'(_, foo, a), '>>'([_, _], foo, a),
     '>>'([_], 1, a), '>>'(foo/[_], foo, a), maplist([_]>>foo, [a])]),
     prolog:called_by(G, yall, user, L) ), L, []).
law(( member(M, [yall, user, lists]), prolog:called_by('>>'([_], foo, a), M, user, L) ), M-L,
    [yall-[foo]]).

:- initialization(( check_laws(lambdas), halt )).
