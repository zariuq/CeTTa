/* The text of what is typed at a prompt, up to its full stop. It is read
 * before it is parsed, so that a mistake in it ends with it, and can be shown
 * in it. */
:- module(system_query_text, ['$query_text'/3, '$text_query'/3]).
:- autoload(library(lists)).

/* '$query_text'(+Stream, +Module, -Text): the text of the next term without its
 * full stop, or end_of_file. Blanks take the place of comments. The syntax is
 * that of Module. What follows on the line is left, unless it is empty or a
 * comment. */
'$query_text'(Stream, Module, Text) :-
    raw_text(Stream, Module, Text0),
    ( atom_string(end_of_file, Text0) -> true ; rest_of_line(Stream) ),
    Text = Text0.

raw_text(Stream, Module, Text) :-
    (   current_prolog_flag(Module:character_escapes, Escapes) -> true ; Escapes = true   ),
    first(Stream, First),
    (   First == -1 -> Text = end_of_file
    ;   place(Stream, Place), From = text(Stream, Escapes, Place, Codes),
        rest(First, start, From, Codes),
        (   Codes == [] -> ended(text(Stream, Escapes, Place, [First|_]), end_of_clause)
        ;   without_last_blanks(Codes, Text)
        )
    ).

rest_of_line(Stream) :-
    peek_code(Stream, Code),
    (   Code == 0'\n -> get_code(Stream, _)
    ;   Code == 0'% -> line_comment(Stream, _, _, _)
    ;   Code \== -1, code_type(Code, space) -> get_code(Stream, _), rest_of_line(Stream)
    ;   true
    ).

first(Stream, First) :-
    get_code(Stream, Code),
    (   Code \== -1, code_type(Code, space) -> first(Stream, First)
    ;   Code == 0'% -> line_comment(Stream, _, _, End), after_comment(End, Stream, First)
    ;   Code == 0'/, peek_code(Stream, 0'*)
    ->  place(Stream, Place), block_comment(Stream, Place, _, _), first(Stream, First)
    ;   First = Code
    ).

after_comment(-1, _, -1) :- !.
after_comment(_, Stream, First) :- first(Stream, First).

/* rest(+Code, +Before, +From, -Codes): Before says what the character before
 * Code belongs to: symbol, number, zero, word, or something else. A full stop
 * does not follow a symbol character, and a quote behind digits starts no
 * quoted item. From is text(Stream, Escapes, Place, All) with the place where the
 * term starts and all codes of its text that are read so far, with an open end. */
rest(-1, _, From, _) :- !,
    ended(From, end_of_file).
rest(0'., Before, text(Stream, _, _, _), Codes) :-
    Before \== symbol,
    peek_code(Stream, Next), ends(Next), !,
    Codes = [].
rest(0'%, _, From, Codes) :- !,
    From = text(Stream, _, _, _),
    line_comment(Stream, Codes, Tail, End),
    (   End == -1 -> ended(From, end_of_file)
    ;   Tail = [End|Codes1], next(layout, From, Codes1)
    ).
rest(0'/, Before, From, Codes) :-
    Before \== symbol,
    From = text(Stream, _, _, _),
    peek_code(Stream, 0'*), !,
    place(Stream, Place),
    Codes = [0' |Codes1],
    block_comment(Stream, Place, Codes1, Tail),
    next(layout, From, Tail).
rest(0'', zero, From, [0''|Codes]) :- !,
    character(From, Codes, Tail),
    next(word, From, Tail).
rest(0'', number, From, [0''|Codes]) :- !,
    next(word, From, Codes).
rest(Quote, _, From, [Quote|Codes]) :-
    quote(Quote), !,
    From = text(Stream, Escapes, _, _),
    place(Stream, Place),
    quoted(Stream, Quote, Escapes, Place, Codes, Tail),
    next(quoted, From, Tail).
rest(Code, Before, From, [Code|Codes]) :-
    kind(Code, Before, Kind),
    next(Kind, From, Codes).

next(Before, From, Codes) :-
    From = text(Stream, _, _, _),
    get_code(Stream, Code),
    rest(Code, Before, From, Codes).

ends(-1) :- !.
ends(0'%) :- !.
ends(Code) :- code_type(Code, space).

quote(0'').
quote(0'").
quote(0'`).

kind(Code, Before, Kind) :-
    (   code_type(Code, digit(_))
    ->  (   ( Before == word ; Before == number ) -> Kind = Before
        ;   Before == zero -> Kind = number
        ;   Code == 0'0 -> Kind = zero
        ;   Kind = number
        )
    ;   code_type(Code, csym) -> Kind = word
    ;   code_type(Code, prolog_symbol) -> Kind = symbol
    ;   Kind = other
    ).

/* The character of 0'c, which may be a quote, two quotes or behind a
 * backslash. */
character(From, Codes, Tail) :-
    From = text(Stream, _, _, _),
    get_code(Stream, Code),
    (   Code == -1 -> ended(From, end_of_file)
    ;   Codes = [Code|Codes1],
        (   Code == 0'\\
        ->  get_code(Stream, Next),
            (   Next == -1 -> ended(From, end_of_file) ; Codes1 = [Next|Tail]   )
        ;   Code == 0'', peek_code(Stream, 0'') -> get_code(Stream, _), Codes1 = [0''|Tail]
        ;   Tail = Codes1
        )
    ).

quoted(Stream, Quote, Escapes, Place, Codes, Tail) :-
    get_code(Stream, Code),
    (   Code == -1 -> open_quote(Quote, Stream, Place)
    ;   Codes = [Code|Codes1],
        (   Code == Quote -> Tail = Codes1
        ;   Code == 0'\\, Escapes == true
        ->  escape(Stream, Codes1, Codes2, End),
            (   End == -1 -> open_quote(Quote, Stream, Place) ; true   ),
            quoted(Stream, Quote, Escapes, Place, Codes2, Tail)
        ;   quoted(Stream, Quote, Escapes, Place, Codes1, Tail)
        )
    ).

open_quote(Quote, Stream, Place) :-
    char_code(Char, Quote),
    syntax_error(end_of_file_in_quoted(Char), Stream, Place).

/* What follows a backslash. A number may have a backslash at its end. */
escape(Stream, [Code|Codes], Tail, Code) :-
    get_code(Stream, Code),
    (   ( Code == 0'x ; code_type(Code, digit(_)) )
    ->  digits(Stream, Codes, Tail)
    ;   Tail = Codes
    ).

digits(Stream, Codes, Tail) :-
    peek_code(Stream, Code),
    (   Code \== -1, code_type(Code, xdigit(_))
    ->  get_code(Stream, _), Codes = [Code|Codes1], digits(Stream, Codes1, Tail)
    ;   Code == 0'\\ -> get_code(Stream, _), Codes = [Code|Tail]
    ;   Tail = Codes
    ).

/* A comment becomes blanks, and its lines stay. */
line_comment(Stream, [0' |Codes], Tail, End) :-
    get_code(Stream, Code),
    (   ( Code == -1 ; Code == 0'\n ) -> End = Code, Codes = Tail
    ;   line_comment(Stream, Codes, Tail, End)
    ).

block_comment(Stream, Place, [0' |Codes], Tail) :-
    get_code(Stream, _),
    in_comment(Stream, Place, Codes, Tail).

in_comment(Stream, Place, Codes, Tail) :-
    get_code(Stream, Code),
    (   Code == -1 -> syntax_error(end_of_file_in_block_comment, Stream, Place)
    ;   Code == 0'*, peek_code(Stream, 0'/)
    ->  get_code(Stream, _), Codes = [0' , 0' |Tail]
    ;   ( Code == 0'\n -> Codes = [Code|Codes1] ; Codes = [0' |Codes1] ),
        in_comment(Stream, Place, Codes1, Tail)
    ).

without_last_blanks(Codes, Text) :-
    string_codes(Whole, Codes),
    split_string(Whole, "", " \t\r\n\f\v", [Stripped]),
    (   sub_string(Whole, 0, _, _, Stripped) -> Text = Stripped ; Text = Whole   ).

/* Places. The one of an item is that of the character that was read last. */
place(Stream, place(Line, LinePos, Count)) :-
    line_count(Stream, Line),
    line_position(Stream, After), LinePos is max(0, After-1),
    character_count(Stream, Read), Count is max(0, Read-1).

/* An end stands behind the last character: on the line of this character, and if
 * the term began on an earlier line, in its column. */
ended(text(Stream, _, place(Line0, LinePos0, _), All), Error) :-
    end_place(All, Line0, LinePos0, Line, LinePos),
    place(Stream, place(_, _, Count)),
    syntax_error(Error, Stream, place(Line, LinePos, Count)).

end_place(Codes, Line, LinePos, Line, LinePos) :- var(Codes), !.
end_place([Code|Codes], Line0, LinePos0, Line, LinePos) :-
    (   Code >= 0'\n, Code =< 0'\r, nonvar(Codes) -> Line1 is Line0+1, LinePos1 = -1
    ;   Code == 0'\t -> Line1 = Line0, LinePos1 is (LinePos0 \/ 7)+1
    ;   Line1 = Line0, LinePos1 is LinePos0+1
    ),
    end_place(Codes, Line1, LinePos1, Line, LinePos).

syntax_error(Error, Stream, place(Line, LinePos, Count)) :-
    (   stream_property(Stream, alias(user_input)) -> Name = user_input ; Name = Stream   ),
    throw(error(syntax_error(Error), stream(Name, Line, LinePos, Count))).

/* '$text_query'(+Text, -Term, +Options): the term of the text. A mistake is
 * shown in the text. */
'$text_query'(Text, Term, Options) :-
    read_term_from_atom(Text, Term, Options).
