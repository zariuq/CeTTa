:- module(apply_macros, [expand_phrase/2]).

expand_phrase(Call, Goal) :- '$expand_phrase'(Call, Goal).
