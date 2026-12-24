/* Comparing versions, and refusing to run on one that is too old.
 *
 * A version is an atom or string Major.Minor[.Patch][-Commits[-Hash]]. Two
 * are compared at the precision of the shorter one: 9.1.2 equals 9.1. */
:- module(prolog_versions, [require_prolog_version/2, require_version/3, cmp_versions/3]).
:- autoload(library(error)).
:- autoload(library(apply)).
:- multifile prolog:message//1, prolog:error_message//1.

/* cmp_versions(?Order, +V1, +V2): Order is one of <, =<, =, >= and >. An
 * unbound one becomes <, > or =. */
cmp_versions(Order, V1, V2) :-
    version(V1, Numbers1, Commits1),
    version(V2, Numbers2, Commits2),
    compare_numbers(Numbers1, Numbers2, Order0),
    (   Order0 == (=)
    ->  compare_commits(Commits1, Commits2, Found)
    ;   Found = Order0
    ),
    (   var(Order)
    ->  ( Found == none -> Order = (=) ; Order = Found )
    ;   holds_for(Order, Orders)
    ->  memberchk(Found, Orders)
    ;   domain_error(comparison_operator, Order)
    ).

holds_for(<, [<]).
holds_for(=<, [<, =]).
holds_for(=, [=]).
holds_for(>=, [>, =]).
holds_for(>, [>]).

compare_numbers([N1|Ns1], [N2|Ns2], Order) :- !,
    compare(Order0, N1, N2),
    (   Order0 == (=)
    ->  compare_numbers(Ns1, Ns2, Order)
    ;   Order = Order0
    ).
compare_numbers(_, _, =).

/* The number of commits since the version, and which was the last. Of two
 * branches with the same number neither is the older one. */
compare_commits(commits(N1, Hash1), commits(N2, Hash2), Order) :- !,
    compare(Order0, N1, N2),
    (   Order0 == (=), Hash1 \== "", Hash2 \== "", Hash1 \== Hash2
    ->  Order = none
    ;   Order = Order0
    ).
compare_commits(_, _, =).

version(Text, _, _) :-
    var(Text), !,
    instantiation_error(Text).
version(Text, Numbers, Commits) :-
    is_of_type(text, Text), !,
    text_to_string(Text, String),
    split_string(String, "-", "", [Release|More]),
    split_string(Release, ".", "", Parts),
    (   maplist(natural, Parts, Numbers0),
        commits(More, Commits0)
    ->  Numbers = Numbers0,
        Commits = Commits0
    ;   domain_error(version_string, Text)
    ).
version(Text, _, _) :-
    type_error(string, Text).

natural(Text, N) :-
    Text \== "",
    string_codes(Text, Codes),
    \+ ( member(Code, Codes), \+ between(0'0, 0'9, Code) ),
    number_codes(N, Codes).

commits([], none).
commits(["DIRTY"|_], none).
commits([Count|More], commits(N, Hash)) :-
    natural(Count, N),
    ( More = [Hash|_], Hash \== "DIRTY" -> true ; Hash = "" ).

/* require_version(+Component, +Available, +Required): Required is a version,
 * the least that will do, or an operator of cmp_versions/3 applied to one,
 * or a combination of these by (,)/2, (;)/2 and (\+)/1. */
require_version(Component, Available, Required) :-
    (   satisfies(Required, Available)
    ->  true
    ;   throw(error(version_error(Component, Available, Required), _))
    ).

satisfies(Required, _) :-
    var(Required), !,
    instantiation_error(Required).
satisfies((A, B), Available) :- !,
    satisfies(A, Available),
    satisfies(B, Available).
satisfies((A ; B), Available) :- !,
    ( satisfies(A, Available) -> true ; satisfies(B, Available) ).
satisfies(\+ A, Available) :- !,
    \+ satisfies(A, Available).
satisfies(Required, Available) :-
    is_of_type(text, Required), !,
    cmp_versions(>=, Available, Required).
satisfies(Required, Available) :-
    compound(Required),
    compound_name_arguments(Required, Order, [Version]), !,
    ( holds_for(Order, _) -> true ; domain_error(comparison_operator, Order) ),
    cmp_versions(Order, Available, Version).
satisfies(Required, _) :-
    type_error(version, Required).

/* require_prolog_version(+Required, +Features): each feature is library(Lib),
 * a flag that is true, Flag(Value), or warning(Feature), which does not have
 * to be there. */
require_prolog_version(Required, Features) :-
    must_be(list, Features),
    current_prolog_flag(version, N),
    Major is N // 10000, Minor is N // 100 mod 100, Patch is N mod 100,
    format(atom(Available), '~d.~d.~d', [Major, Minor, Patch]),
    require_version('SWI-Prolog', Available, Required),
    maplist(require_feature, Features).

require_feature(Feature) :-
    var(Feature), !,
    instantiation_error(Feature).
require_feature(warning(Feature)) :- !,
    must_be(nonvar, Feature),
    (   feature(Feature)
    ->  true
    ;   print_message(warning, error(existence_error(prolog_feature, warning(Feature)), _))
    ).
require_feature(Feature) :-
    (   feature(Feature)
    ->  true
    ;   existence_error(prolog_feature, Feature)
    ).

feature(library(Library)) :- !,
    exists_source(library(Library)).
feature(Flag) :-
    atom(Flag), !,
    current_prolog_flag(Flag, true).
feature(Feature) :-
    compound(Feature), !,
    compound_name_arguments(Feature, Flag, [Value]),
    current_prolog_flag(Flag, Value).
feature(Feature) :-
    type_error(atom, Feature).

prolog:error_message(version_error(Component, Available, Required)) -->
    [ '~w ~w is needed, but this is version ~w'-[Component, Needed, Available] ],
    { phrase(needed(Required), Parts), atomic_list_concat(Parts, Needed) }.
prolog:error_message(existence_error(prolog_feature, warning(Feature))) -->
    [ 'The program works better with a Prolog that has ~p'-[Feature] ].

needed((A, B)) --> !, needed(A), [' and '], needed(B).
needed((A ; B)) --> !, ['('], needed(A), [' or '], needed(B), [')'].
needed(\+ A) --> !, ['not ('], needed(A), [')'].
needed(<(V)) --> !, ['before ', V].
needed(=<(V)) --> !, ['up to ', V].
needed(=(V)) --> !, [V].
needed(>=(V)) --> !, [V, ' or later'].
needed(>(V)) --> !, ['after ', V].
needed(V) --> [V, ' or later'].
