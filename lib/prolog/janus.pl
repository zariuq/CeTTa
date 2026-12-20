:- module(janus, [py_call/1, py_call/2, py_call/3, py_is_object/1]).
py_call(Call) :- py_call(Call, _).
py_call(Call, Result) :- py_call(Call, Result, []).
py_call(Call, Result, Options) :- '$py_call'(Call, Result, Options).
py_is_object(Term) :- '$py_is_object'(Term).
