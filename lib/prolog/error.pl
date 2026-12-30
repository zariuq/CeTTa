:- module(error, [instantiation_error/1, uninstantiation_error/1, type_error/2, domain_error/2,
                  existence_error/2, existence_error/3, permission_error/3,
                  representation_error/1, resource_error/1, syntax_error/1,
                  must_be/2, is_of_type/2, current_type/3, current_encoding/1,
                  is_list_or_partial_list/1]).
:- multifile has_type/2.

instantiation_error(_) :- throw(error(instantiation_error, _)).
uninstantiation_error(X) :- throw(error(uninstantiation_error(X), _)).
type_error(Type, X) :- throw(error(type_error(Type, X), _)).
domain_error(Domain, X) :- throw(error(domain_error(Domain, X), _)).
existence_error(Kind, X) :- throw(error(existence_error(Kind, X), _)).
existence_error(Kind, X, Among) :- throw(error(existence_error(Kind, X, Among), _)).
permission_error(Action, Kind, X) :- throw(error(permission_error(Action, Kind, X), _)).
representation_error(Limit) :- throw(error(representation_error(Limit), _)).
resource_error(Resource) :- throw(error(resource_error(Resource), _)).
syntax_error(Reason) :- throw(error(syntax_error(Reason), _)).

must_be(Type, X) :-
    ( is_of_type(Type, X) -> true
    ; current_type(Type, _, _) -> refuse(Type, X)
    ; existence_error(type, Type) ).

is_of_type(Type, X) :-
    ( var(Type) -> instantiation_error(Type) ; has_type(Type, X) -> true ).

current_type(Type, X, Body) :-
    clause(error:has_type(Type, X), Test),
    ( Test == true -> Body = true ; Body = error:Test ).

% X is not of the type. An unfinished term could still become one.
refuse(var, X) :- !, uninstantiation_error(X).
refuse(cyclic, X) :- !, domain_error(cyclic_term, X).
refuse(acyclic, X) :- !, domain_error(acyclic_term, X).
refuse(Type, X) :- unfinished(Type, X), !, instantiation_error(X).
refuse(chars, X) :- !, must_be(list(char), X).
refuse(codes, X) :- !, must_be(list(code), X).
refuse(list(Type), X) :- is_list(X), !, elements_must_be(X, Type).
refuse(oneof(Set), _) :- \+ is_list(Set), !, type_error(list, Set).
refuse(list_or_partial_list, X) :- !, type_error(list, X).
refuse(Type, X) :- type_error(Type, X).

unfinished(_, X) :- var(X).
unfinished(list, X) :- is_list_or_partial_list(X).
unfinished(list(_), X) :- \+ is_list(X), is_list_or_partial_list(X).
unfinished(chars, X) :- unfinished(list(char), X).
unfinished(codes, X) :- unfinished(list(code), X).
unfinished(Type, X) :- closed(Type), \+ ground(X).

% Types whose terms contain no variables.
closed(ground).
closed(oneof(_)).
closed(text).
closed(string).
closed(rational).
closed(stream).

elements_must_be([], _).
elements_must_be([X|Xs], Type) :- must_be(Type, X), elements_must_be(Xs, Type).

% Inspect only the spine. Binding an open tail, even temporarily, can wake a goal.
is_list_or_partial_list(Xs) :-
    '$skip_list'(_, Xs, End),
    ( var(End) -> true ; End == [] ).

% A program can add clauses for types of its own.
has_type(any, _).
has_type(address, X) :- is_address(X).
has_type(atom, X) :- atom(X).
has_type(atomic, X) :- atomic(X).
has_type(between(Lo,Hi), X) :-
    ( integer(Lo) -> integer(X), between(Lo, Hi, X) ; number(X), X >= Lo, X =< Hi ).
has_type(boolean, X) :- ( X == true ; X == false ), !.
has_type(callable, X) :- callable(X).
has_type(char, X) :- atom(X), atom_length(X, 1).
has_type(code, X) :- integer(X), X >= 0, X =< 0x10ffff.
has_type(chars, X) :- has_type(list(char), X).
has_type(codes, X) :- has_type(list(code), X).
has_type(text, X) :- ( atom(X) ; string(X) ; has_type(chars, X) ; has_type(codes, X) ), !.
has_type(compound, X) :- compound(X).
has_type(compound(Shape), X) :-
    compound(X), compound_name_arguments(Shape, Name, Types),
    compound_name_arguments(X, Name, Args), all_of(Args, Types).
has_type(constant, X) :- atomic(X).
has_type(float, X) :- float(X).
has_type(ground, X) :- ground(X).
has_type(cyclic, X) :- cyclic_term(X).
has_type(acyclic, X) :- acyclic_term(X).
has_type(integer, X) :- integer(X).
has_type(nonneg, X) :- integer(X), X >= 0.
has_type(positive_integer, X) :- integer(X), X >= 1.
has_type(negative_integer, X) :- integer(X), X < 0.
has_type(nonvar, X) :- nonvar(X).
has_type(number, X) :- number(X).
has_type(oneof(Set), X) :- ground(X), \+ \+ memberchk(X, Set).
has_type(pair, X) :- nonvar(X), X = _-_.
has_type(proper_list, X) :- is_list(X).
has_type(list, X) :- is_list(X).
has_type(list_or_partial_list, X) :- is_list_or_partial_list(X).
has_type(symbol, X) :- atom(X).
has_type(var, X) :- var(X).
has_type(rational, X) :- rational(X).
has_type(string, X) :- string(X).
has_type(stream, X) :- is_stream(X).
has_type(encoding, X) :- current_encoding(X).
has_type(dict, X) :- is_dict(X).
has_type(list(Type), X) :-
    is_list(X), ( var(Type) -> instantiation_error(Type) ; each_is(X, Type) ).
has_type(list_or_partial_list(Type), X) :-
    is_list_or_partial_list(X), ( var(Type) -> instantiation_error(Type) ; each_known_is(X, Type) ).
has_type(type, X) :- nonvar(X), current_type(X, _, _), !.
has_type((A,B), X) :- is_of_type(A, X), is_of_type(B, X).
has_type((A;B), X) :- ( is_of_type(A, X) -> true ; is_of_type(B, X) ).
has_type(\A, X) :- \+ is_of_type(A, X).

each_is([], _).
each_is([X|Xs], Type) :- is_of_type(Type, X), each_is(Xs, Type).
each_known_is(Xs, Type) :- ( nonvar(Xs), Xs = [X|Ys] -> is_of_type(Type, X), each_known_is(Ys, Type) ; true ).
all_of([], []).
all_of([X|Xs], [Type|Types]) :- ( has_type(Type, X) -> all_of(Xs, Types) ).

current_encoding(octet).
current_encoding(ascii).
current_encoding(iso_latin_1).
current_encoding(text).
current_encoding(utf8).
current_encoding(utf16be).
current_encoding(utf16le).
current_encoding(unicode_be).
current_encoding(unicode_le).
current_encoding(wchar_t).
