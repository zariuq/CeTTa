:- module(system_text, [atom_number/2, name/2, number_string/2, term_string/2, term_string/3,
                        text_to_string/2, atomic_concat/3, string_code/3, get_string_code/3,
                        read_term_from_atom/3, normalize_space/2, string_bytes/3,
                        wildcard_match/2, wildcard_match/3, sub_atom_icasechk/3,
                        dwim_match/2, dwim_match/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).

% $text(X, Allowed, Type, S): S is the text of X, an atom or a string. The sum Allowed adds
% numbers (1) and lists of characters or codes (2), leaves out atoms (4) and reports a wrong list
% as a whole (8).
simple_text(X, S) :- '$text'(X, 1, string, S).
unnumbered_text(X, S) :- '$text'(X, 2, string, S).
any_text(X, S) :- '$text'(X, 3, string, S).
listed_text(X, S) :- '$text'(X, 6, list, S).

% A number exactly as a program could write it: no layout around it or after its sign.
number_text(S, N) :-
    string_codes(S, Codes), Codes = [C|Rest], C > 0' ,
    last(Codes, E), E > 0' ,
    ( memberchk(C, `+-`) -> Rest = [D|_], D > 0' , ( C =:= 0'+ -> Digits = Rest ; Digits = Codes )
    ; Digits = Codes ),
    \+ ( C =:= 0'+, Rest = [D|_], memberchk(D, `+-`) ),
    catch(number_codes(N, Digits), error(syntax_error(_),_), fail).

atom_number(Atom, Number) :-
    ( ( atom(Atom) ; string(Atom) ) -> atom_string(Atom, S), number_text(S, N), Number = N
    ; nonvar(Number) -> must_be(number, Number), atom_string(A, Number), Atom = A
    ; must_be(atom, Atom) ).

name(X, Codes) :-
    ( var(X) -> listed_text(Codes, S), ( number_text(S, N) -> X = N ; atom_string(A, S), X = A )
    ; atomic(X), X \== [] ->
      ( atom_codes(X, Codes0), Codes = Codes0 -> true
      ; \+ open_list(Codes), listed_text(Codes, S),
        ( number_text(S, N) -> X = N ; atom_string(A, S), X = A ) )
    ; type_error(atomic, X) ).
open_list(Xs) :- var(Xs), !.
open_list([X|Xs]) :- ( var(X) -> true ; open_list(Xs) ).

number_string(Number, String) :-
    ( nonvar(Number), \+ number(Number) -> type_error(number, Number)
    ; var(String) -> must_be(number, Number), atom_string(Number, String)
    ; nonvar(Number), open_list(String) -> string_codes(Number, String)
    ; '$text'(String, 14, string, S), number_text(S, N), Number = N ).

term_string(Term, String) :- term_string(Term, String, []).
term_string(Term, String, Options) :-
    ( var(String) ->
      ( option(quoted(_), Options) -> Write = Options ; Write = [quoted(true)|Options] ),
      with_output_to(string(String), write_term(Term, Write))
    ; any_text(String, S), term_from(S, T, Options),
      ( T == end_of_file -> syntax_error(end_of_string) ; Term = T ) ).
% The text of one term, which needs no full stop at its end.
term_from(S, Term, Options) :-
    string_concat(S, " \n.", Ended),
    ( catch(read_from(Ended, T, Options), error(syntax_error(end_of_clause),_), T = end_of_file) -> Term = T ).
read_from(S, Term, Options) :-
    open_string(S, Stream),
    setup_call_cleanup(true, read_term(Stream, Term, Options), close(Stream)).

read_term_from_atom(Text, Term, Options) :-
    unnumbered_text(Text, S), term_from(S, T, Options), Term = T.

text_to_string(Text, String) :-
    '$text'(Text, 2, text, S), ( var(String) -> String = S ; string_codes(S, String) ).
atomic_concat(X, Y, Atom) :- atom_concat(X, Y, Atom0), Atom = Atom0.

string_code(I, Text, Code) :-
    unnumbered_text(Text, S),
    ( var(I) -> string_codes(S, Codes), nth1(I, Codes, Code)
    ; must_be(integer, I), ( I < 0 -> domain_error(not_less_than_zero, I) ; true ),
      code_at(I, S, Code) ).
code_at(I, S, Code) :- I > 0, J is I-1, sub_string(S, J, 1, _, C), string_codes(C, [D]), Code = D.
get_string_code(I, Text, Code) :-
    any_text(Text, S), string_length(S, N), must_be(integer, I),
    ( I >= 1, I =< N -> code_at(I, S, Code) ; domain_error(range(1,N), I) ).

% The words of the text, one space apart.
normalize_space(Out, Text) :-
    simple_text(Text, S), string_codes(S, Codes),
    words(Codes, Words), spaced(Words, Out0),
    output_text(Out, Out0).
words(Codes, Words) :-
    skip_layout(Codes, Rest),
    ( Rest == [] -> Words = [] ; word(Rest, Word, More), Words = [Word|Ws], words(More, Ws) ).
skip_layout([C|Cs], Rest) :- layout(C), !, skip_layout(Cs, Rest).
skip_layout(Cs, Cs).
word([C|Cs], [C|Word], Rest) :- \+ layout(C), !, word(Cs, Word, Rest).
word(Cs, [], Cs).
layout(C) :- ( C =< 0'  ; C >= 0x7f, C =< 0xa0 ; C >= 0x2000, C =< 0x200a ; memberchk(C, [0x1680,0x2028,0x2029,0x202f,0x205f,0x3000]) ), !.
spaced([], []).
spaced([W|Ws], Codes) :- append(W, Rest, Codes), ( Ws == [] -> Rest = [] ; Rest = [0' |More], spaced(Ws, More) ).
output_text(Out, Codes) :-
    ( var(Out) -> instantiation_error(Out)
    ; Out = atom(A) -> atom_codes(B, Codes), A = B
    ; Out = string(S) -> string_codes(T, Codes), S = T
    ; Out = codes(Cs) -> Cs = Codes
    ; Out = codes(Cs, Tail) -> append(Codes, Tail, Cs)
    ; Out = chars(Cs) -> atom_codes(A, Codes), atom_chars(A, Cs)
    ; Out = chars(Cs, Tail) -> atom_codes(A, Codes), atom_chars(A, Bs), append(Bs, Tail, Cs)
    ; is_stream(Out) -> string_codes(S, Codes), write(Out, S)
    ; type_error(output, Out) ).

% The bytes of the text in an encoding.
string_bytes(String, Bytes, Encoding) :-
    must_be(atom, Encoding),
    ( coding(Encoding, Kind) -> true ; domain_error(encoding, Encoding) ),
    ( nonvar(String) ->
      '$text'(String, 2, string, S), string_codes(S, Codes), encode(Codes, Kind, Bytes0), Bytes = Bytes0
    ; must_be(list, Bytes), bytes(Bytes), decode(Bytes, Kind, Codes), string_codes(String, Codes) ).
coding(octet, bytes(0x100)).
coding(ascii, bytes(0x80)).
coding(iso_latin_1, bytes(0x100)).
coding(text, utf8).
coding(utf8, utf8).
coding(utf16be, pairs(big)).
coding(utf16le, pairs(little)).
coding(unicode_be, pairs(big)).
coding(unicode_le, pairs(little)).
bytes([]).
bytes([B|Bs]) :-
    ( var(B) -> instantiation_error(B)
    ; integer(B), B >= 0 -> ( B < 0x100 -> true ; representation_error(encoding) )
    ; type_error(character_code, B) ),
    bytes(Bs).
encode([], _, []).
encode([C|Cs], Kind, Bytes) :- encoded(Kind, C, Bytes, Rest), encode(Cs, Kind, Rest).
encoded(bytes(End), C, [C|Rest], Rest) :- ( C < End -> true ; representation_error(encoding) ).
encoded(utf8, C, Bytes, Rest) :-
    ( C < 0x80 -> Bytes = [C|Rest]
    ; C < 0x800 -> A is 0xc0 \/ C>>6, trailing(C, B), Bytes = [A,B|Rest]
    ; C < 0x10000 -> A is 0xe0 \/ C>>12, trailing(C>>6, B), trailing(C, D), Bytes = [A,B,D|Rest]
    ; A is 0xf0 \/ C>>18, trailing(C>>12, B), trailing(C>>6, D), trailing(C, E),
      Bytes = [A,B,D,E|Rest] ).
encoded(pairs(Order), C, Bytes, Rest) :-
    ( C < 0x10000 -> unit(Order, C, Bytes, Rest)
    ; H is 0xd800 + ((C-0x10000)>>10), L is 0xdc00 + ((C-0x10000)/\0x3ff),
      unit(Order, H, Bytes, More), unit(Order, L, More, Rest) ).
trailing(Bits, Byte) :- Byte is 0x80 \/ (Bits/\0x3f).
unit(Order, U, [A,B|Rest], Rest) :-
    H is U>>8, L is U/\0xff, ( Order = big -> A = H, B = L ; A = L, B = H ).
decode([], _, []).
decode([B|Bs], Kind, [C|Cs]) :- decoded(Kind, B, Bs, C, Rest), decode(Rest, Kind, Cs).
decoded(bytes(End), B, Bs, B, Bs) :- ( B < End -> true ; representation_error(encoding) ).
% A byte that does not begin a sequence stands for itself.
decoded(utf8, B, Bs, C, Rest) :-
    ( lead(B, N, C0, Least), continued(N, Bs, C0, C1, More), C1 >= Least, C1 =< 0x10ffff ->
      C = C1, Rest = More
    ; C = B, Rest = Bs ).
decoded(pairs(Order), B, Bs, C, Rest) :-
    ( pair(Order, [B|Bs], U, Cs) -> true ; syntax_error(incomplete_multibyte_sequence) ),
    ( U < 0xd800 -> C = U, Rest = Cs
    ; U >= 0xe000 -> C = U, Rest = Cs
    ; U >= 0xdc00 -> representation_error(code_point)
    ; Cs = [_], syntax_error(incomplete_multibyte_sequence)
    ; pair(Order, Cs, V, Rest), V >= 0xdc00, V < 0xe000 -> C is 0x10000 + ((U-0xd800)<<10) + V-0xdc00
    ; syntax_error(illegal_utf16_sequence) ).
pair(Order, [B,D|Bs], U, Bs) :- ( Order = big -> U is B<<8 \/ D ; U is D<<8 \/ B ).
lead(B, 1, C, 0x80) :- B >= 0xc0, B < 0xe0, C is B/\0x1f.
lead(B, 2, C, 0x800) :- B >= 0xe0, B < 0xf0, C is B/\0x0f.
lead(B, 3, C, 0x10000) :- B >= 0xf0, B < 0xf8, C is B/\0x07.
continued(0, Bs, C, C, Bs) :- !.
continued(N, [B|Bs], C0, C, Rest) :-
    B/\0xc0 =:= 0x80,
    C1 is C0<<6 \/ (B/\0x3f), M is N-1, continued(M, Bs, C1, C, Rest).

% In a pattern * stands for any text, ? for one character, [a-z_] for one of a set, {a,b} for one of
% several patterns, and \\ takes the next character as it is.
wildcard_match(Pattern, Text) :- wildcard_match(Pattern, Text, []).
wildcard_match(Pattern, Text, Options) :-
    any_text(Pattern, P), any_text(Text, S),
    option(case_sensitive(Case), Options, true), must_be(boolean, Case),
    string_codes(P, Ps), parts(Ps, whole, Parts, []),
    string_codes(S, Codes), matches(Parts, Codes, Case), !.
parts([], _, [], []).
parts([C|Cs], In, Parts, Rest) :-
    ( In == braces, memberchk(C, `,}`) -> Parts = [], Rest = [C|Cs]
    ; part(C, Cs, Part, Ds), Parts = [Part|More], parts(Ds, In, More, Rest) ).
part(0'*, Cs, any, Cs) :- !.
part(0'?, Cs, one, Cs) :- !.
part(0'\\, [C|Cs], C, Cs) :- !.
part(0'[, Cs, set(Set), Rest) :- !, set(Cs, Set, Rest).
part(0'{, Cs, either(Patterns), Rest) :- !, either(Cs, Patterns, Rest).
part(C, Cs, C, Cs).
set([], _, _) :- syntax_error('Unmatched \'[\'').
set([C|Cs], Set, Rest) :-
    ( C =:= 0'] -> Set = [], Rest = Cs
    ; set_item(C, Cs, A, As),
      ( As = [0'-,D|Ds], D =\= 0'] -> set_item(D, Ds, B, Bs) ; B = A, Bs = As ),
      Set = [A-B|More], set(Bs, More, Rest) ).
set_item(C, Cs, D, Ds) :- ( C =:= 0'\\, Cs = [D|Ds] -> true ; D = C, Ds = Cs ).
either(Cs, [Pattern|Patterns], Rest) :-
    parts(Cs, braces, Pattern, More),
    ( More = [0',|Ds] -> either(Ds, Patterns, Rest)
    ; More = [_|Rest] -> Patterns = []
    ; syntax_error('Unmatched \'{\'') ).

matches([], [], _).
matches([P|Ps], Cs, Case) :- matches(P, Ps, Cs, Case).
matches(any, Ps, Cs, Case) :- matches(Ps, Cs, Case).
matches(any, Ps, [_|Cs], Case) :- matches(any, Ps, Cs, Case).
matches(one, Ps, [_|Cs], Case) :- matches(Ps, Cs, Case).
matches(set(Set), Ps, [C|Cs], Case) :-
    member(A-B, Set), C >= A, C =< B, !, matches(Ps, Cs, Case).
matches(either(Patterns), Ps, Cs, Case) :-
    member(Pattern, Patterns), append(Pattern, Ps, Qs), matches(Qs, Cs, Case).
matches(D, Ps, [C|Cs], Case) :-
    integer(D), ( C =:= D -> true ; Case == false, lower(C, L), lower(D, L) ),
    matches(Ps, Cs, Case).
lower(C, L) :-
    ( C < 0x80 -> ( C >= 0'A, C =< 0'Z -> L is C+0x20 ; L = C )
    ; char_code(X, C), downcase_atom(X, Y), char_code(Y, L) ).

% The first place of Part in Text, where a small letter of Part also takes the capital.
sub_atom_icasechk(Text, Start, Part) :-
    any_text(Text, S), any_text(Part, P),
    string_codes(S, Codes), string_codes(P, Ps),
    ( var(Start) -> true ; must_be(integer, Start) ),
    found_at(Codes, 0, Ps, Start), !.
found_at(Codes, I, Ps, I) :- begins(Ps, Codes).
found_at([_|Codes], I, Ps, Start) :- J is I+1, found_at(Codes, J, Ps, Start).
begins([], _).
begins([P|Ps], [C|Cs]) :- ( P =:= C -> true ; lower(C, P) ), begins(Ps, Cs).

% Do two names differ so little that one can stand for the other by a slip? Between short ones that
% says nothing.
dwim_match(X, Y) :- dwim_match(X, Y, _), !.
dwim_match(X, Y, Difference) :-
    atomic(X), atomic(Y), atom_codes(X, Xs), atom_codes(Y, Ys),
    slip(Xs, Ys, Found), !, Difference = Found.
slip(Xs, Xs, equal) :- !.
slip(Xs, Ys, Difference) :-
    length(Xs, N), length(Ys, M), N >= 3, M >= 3, after_common_start(Xs, Ys, Xs1, Ys1),
    ( Xs1 = [_|Rest], Ys1 = [_|Rest] -> Difference = mismatched_char
    ; Xs1 = [A,B|Rest], Ys1 = [B,A|Rest] -> Difference = transposed_char
    ; ( Xs1 = [_|Ys1] ; Ys1 = [_|Xs1] ) -> Difference = inserted_char
    ; name_words(Xs, Us), name_words(Ys, Vs),
      ( append(Us, Word), append(Vs, Word) -> Difference = separated
      ; append(Before, [U,V|After], Us), append(Before, [V,U|After], Vs) -> Difference = transposed_word ) ).
after_common_start([X|Xs], [X|Ys], Xs1, Ys1) :- !, after_common_start(Xs, Ys, Xs1, Ys1).
after_common_start(Xs, Ys, Xs, Ys).
% The words of a name are divided by _ or start with a capital.
name_words([], [[]]).
name_words([C|Cs], Words) :-
    ( C =:= 0'_ -> Words = [[]|Words1], name_words(Cs, Words1)
    ; name_words(Cs, [Word|Words1]), lower(C, D),
      ( D =\= C -> Words = [[],[D|Word]|Words1] ; Words = [[D|Word]|Words1] ) ).
