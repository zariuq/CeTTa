:- module(unicode, [unicode_map/3, unicode_nfc/2, unicode_nfd/2, unicode_nfkc/2,
                    unicode_nfkd/2, unicode_nfkc_casefold/2, unicode_casefold/2,
                    unicode_version/1, unicode_codepoint_valid/1]).
:- autoload(library(error), [must_be/2]).
:- '$unicode_register'.

unicode_version(Version) :- '$unicode_version'(Version).
unicode_map(Text, Atom, Options) :- '$unicode_map'(Text, Atom, Options).
unicode_nfc(Text, Atom) :- unicode_map(Text, Atom, [stable,compose]).
unicode_nfd(Text, Atom) :- unicode_map(Text, Atom, [stable,decompose]).
unicode_nfkc(Text, Atom) :- unicode_map(Text, Atom, [stable,compat,compose]).
unicode_nfkd(Text, Atom) :- unicode_map(Text, Atom, [stable,compat,decompose]).
unicode_casefold(Text, Atom) :- unicode_map(Text, Atom, [casefold]).
unicode_nfkc_casefold(Text, Atom) :- unicode_map(Text, Atom, [stable,compat,compose,ignore,casefold]).

unicode_codepoint_valid(C) :-
    must_be(integer, C), C >= 0, C =< 0x10ffff,
    \+ between(0xd800, 0xdfff, C), \+ between(0xfdd0, 0xfdef, C),
    C /\ 0xffff < 0xfffe.
