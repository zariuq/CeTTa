:- module(system_locales, [
    current_locale/1, set_locale/1, locale_create/3, locale_destroy/1, locale_property/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).

/* A locale tells how numbers are written for people. It has a name, or it is
 * the term '$locale'(Point, Separator, Groups): the decimal point, what goes
 * between the groups of digits before it, and the size of each group from the
 * right. The last size can be repeat(Size). */
current_locale(Locale) :- '$host_service'(current_locale(Locale)).
set_locale(Locale) :- '$host_service'(set_locale(Locale)).
locale_destroy(Locale) :- '$host_service'(locale_destroy(Locale)).

/* Default is a locale or what the system calls one. */
locale_create(Locale, Default, Options) :-
    '$host_service'(locale_parts(Default, Parts)),
    must_be(list, Options),
    changed(Options, Parts, New, [], Alias),
    '$host_service'(locale_create(New, Alias, Created)),
    Locale = Created.

changed([], Parts, Parts, Alias, Alias).
changed([Option|Options], Parts0, Parts, Alias0, Alias) :-
    ( var(Option) -> instantiation_error(Option) ; true ),
    ( compound(Option), functor(Option, Name, 1) -> true ; type_error(locale_property, Option) ),
    arg(1, Option, Value),
    change(Name, Value, Parts0, Parts1, Alias0, Alias1),
    changed(Options, Parts1, Parts, Alias1, Alias).

change(alias, Name, Parts, Parts, _, Name) :- !, must_be(atom, Name).
change(decimal_point, X, '$locale'(_,S,G), '$locale'(X,S,G), Alias, Alias) :- !, must_be(atom, X).
change(thousands_sep, X, '$locale'(P,_,G), '$locale'(P,X,G), Alias, Alias) :- !, must_be(atom, X).
change(grouping, X, '$locale'(P,S,_), '$locale'(P,S,X), Alias, Alias) :- !.
change(_, _, Parts, Parts, Alias, Alias).

locale_property(Locale, Property) :-
    ( var(Property) -> true ; known(Property) ),
    '$host_service'(locale_names(Names)),
    (   var(Locale) -> member(Locale, Names)
    ;   Locale = '$locale'(_,_,_) -> true
    ;   memberchk(Locale, [current_locale|Names])
    ),
    '$host_service'(locale_parts(Locale, Parts)),
    property(Property, Locale, Names, Parts).

known(Property) :-
    ( callable(Property) -> true ; type_error(locale_property, Property) ),
    ( functor(Property, Name, 1), memberchk(Name, [alias, decimal_point, thousands_sep, grouping]) -> true
    ; domain_error(locale_property, Property) ).

property(alias(Alias), Locale, Names, _) :-
    ( Locale == current_locale -> current_locale(Alias) ; Alias = Locale ),
    atom(Alias), memberchk(Alias, Names).
property(decimal_point(Point), _, _, '$locale'(Point,_,_)) :- Point \== ''.
property(thousands_sep(Separator), _, _, '$locale'(_,Separator,_)) :- Separator \== ''.
property(grouping(Groups), _, _, '$locale'(_,_,Groups)) :- Groups \== [].
