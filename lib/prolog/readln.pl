/* Lines and sentences from the current input, as lists of words and numbers. */
:- module(readln, [readln/1, readln/2, readln/5]).
:- autoload(library(error), [type_error/2]).
:- autoload(library(lists), [append/3]).

/* readln(-Words): up to the end of the line, with end_of_file as the last word if the input ends. */
readln(Words) :-
    text(`\n`, Text, Last), words(Text, `_0123456789`, uppercase, Words0),
    ( Last == end_of_file -> append(Words0, [end_of_file], Words) ; Words = Words0 ).
readln(Words, Last) :-
    text(`\n`, Text, Last0), words(Text, `_0123456789`, uppercase, Words), Last = Last0.

/* readln(-Words, -Last, ?Stops, ?InWords, ?Case): up to one of the characters Stops. InWords are those
 * that belong to words besides the letters. With lowercase the capitals become small. */
readln(Words, Last, Stops, InWords, Case) :-
    characters(Stops, `\n`, Stops1), characters(InWords, `_0123456789`, InWords1),
    ( InWords1 = [_|_] -> true ; InWords1 == [] -> true ; type_error(list, InWords1) ),
    ( var(Case) -> Case1 = lowercase ; Case1 = Case ),
    text(Stops1, Text, Last0), words(Text, InWords1, Case1, Words), Last = Last0.

characters(Given, Default, Characters) :-
    (   var(Given) -> Characters = Default
    ;   string(Given) -> string_codes(Given, Characters)
    ;   Characters = Given
    ).

/* text(+Stops, -Codes, -Last): Last ends the text and belongs to it. After \ any character does. */
text(Stops, Codes, Last) :- get_code(Code), text(Code, Stops, Codes, Last).
text(-1, _, Codes, Last) :- !, Codes = [], Last = end_of_file.
text(0'\\, Stops, Codes, Last) :- !,
    get_code(Code),
    (   Code =:= -1 -> Codes = [], Last = end_of_file
    ;   Codes = [Code|Codes1], text(Stops, Codes1, Last)
    ).
text(Code, Stops, [Code|Codes], Last) :-
    ( Stops = [_|_], memberchk(Code, Stops) -> Codes = [], Last = Code ; text(Stops, Codes, Last) ).

/* ----- The words of a text ----- */

words([], _, _, []).
words([Code|Codes], InWords, Case, Words) :-
    (   code_type(Code, space)
    ->  words(Codes, InWords, Case, Words)
    ;   Words = [Word|Words1],
        (   number(Code, Codes, Number, Rest) -> number_codes(Word, Number)
        ;   in_word(Code, InWords, Case, First)
        ->  rest_of_word(Codes, InWords, Case, Letters, Rest), name(Word, [First|Letters])
        ;   Rest = Codes, name(Word, [Code])
        ),
        words(Rest, InWords, Case, Words1)
    ).

in_word(Code, InWords, Case, Letter) :-
    (   code_type(Code, upper(Small)) -> ( Case == lowercase -> Letter = Small ; Letter = Code )
    ;   code_type(Code, lower) -> Letter = Code
    ;   InWords = [_|_], memberchk(Code, InWords), Letter = Code
    ).
rest_of_word([Code|Codes], InWords, Case, [Letter|Letters], Rest) :-
    in_word(Code, InWords, Case, Letter), !, rest_of_word(Codes, InWords, Case, Letters, Rest).
rest_of_word(Rest, _, _, [], Rest).

/* Digits, or a point with digits behind it, or both. */
number(0'., [Code|Codes], [0'0, 0'., Code|Digits], Rest) :- !,
    digit(Code), digits(Codes, Digits, [], Rest).
number(Code, Codes, [Code|Digits], Rest) :-
    digit(Code), digits(Codes, Digits, Digits1, Rest1),
    (   Rest1 = [0'., Code1|Codes1], digit(Code1)
    ->  Digits1 = [0'., Code1|Digits2], digits(Codes1, Digits2, [], Rest)
    ;   Digits1 = [], Rest = Rest1
    ).
digits([Code|Codes], [Code|Digits], End, Rest) :- digit(Code), !, digits(Codes, Digits, End, Rest).
digits(Rest, End, End, Rest).
digit(Code) :- Code >= 0'0, Code =< 0'9.
