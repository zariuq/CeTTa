/* Universally unique identifiers (RFC 4122). New ones are made of random bits: version 4. */
:- module(uuid, [uuid/1, uuid/2, is_uuid/1, uuid_property/2]).
:- autoload(library(error), [domain_error/2]).
:- autoload(library(option), [option/3]).

/* uuid(-UUID, +Options): the options are version(4) and format(atom or integer). A name, which the
 * versions 3 and 5 are made of, is refused. */
uuid(UUID) :- uuid(UUID, []).
uuid(UUID, Options) :-
    option(version(Version), Options, 4), option(format(Format), Options, atom),
    (   Version == 4, memberchk(Format, [atom, integer]), \+ named(Options) -> true
    ;   domain_error(uuid_options, Options)
    ),
    High is (random(1<<48) << 16) \/ 0x4000 \/ random(1<<12),
    Low is (0b10 << 62) \/ random(1<<62), Number is (High << 64) \/ Low,
    ( Format == integer -> UUID = Number ; written(Number, UUID0), UUID = UUID0 ).
named(Options) :-
    member(Kind, [dns, url, oid, x500]), functor(Option, Kind, 1), memberchk(Option, Options), !.

/* Groups of 8, 4, 4, 4 and 12 digits. */
written(Number, UUID) :-
    format(string(Digits), '~|~`0t~16r~32+', [Number]),
    findall(Group, ( member(From-Length, [0-8, 8-4, 12-4, 16-4, 20-12]),
                     sub_string(Digits, From, Length, _, Group) ), Groups),
    atomic_list_concat(Groups, -, UUID).

/* is_uuid(@UUID): small and capital letters are the same. */
is_uuid(UUID) :- atom(UUID), groups(UUID, _).
groups(UUID, Numbers) :-
    atom_length(UUID, 36), atomic_list_concat(Groups, -, UUID),
    numbers(Groups, [8, 4, 4, 4, 12], Numbers).
numbers([], [], []).
numbers([Group|Groups], [Length|Lengths], [Number|Numbers]) :-
    atom_length(Group, Length), atom_codes(Group, Codes), number(Codes, 0, Number),
    numbers(Groups, Lengths, Numbers).
number([], Number, Number).
number([Code|Codes], Number0, Number) :-
    code_type(Code, xdigit(Weight)), Number1 is 16*Number0+Weight, number(Codes, Number1, Number).

/* uuid_property(+UUID, ?Property): version(Version), and time(Stamp) if it was made of a time. */
uuid_property(UUID, Property) :- groups(UUID, Numbers), property(Property, Numbers).
property(version(Version), [_, _, High|_]) :- Version is High >> 12.
/* The time counts steps of 100 ns from the 15th of October 1582 on. */
property(time(Stamp), [Low, Middle, High|_]) :-
    Version is High >> 12, memberchk(Version, [1, 2]),
    Stamp is (((High /\ 0xfff) << 48 \/ Middle << 32 \/ Low) - 0x01b21dd213814000) / 10000000.0.
