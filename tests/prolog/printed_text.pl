:- use_module(laws).
:- use_module(library(portray_text)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Lists of character codes are printed as text. */
printed(X, S) :- with_output_to(string(S), print(X)).
/* with(+Settings, :Goal): settings for one goal. */
:- meta_predicate with(+, 0).
with([], Goal) :- once(Goal).
with([Key=Value|Settings], Goal) :-
    set_portray_text(Key, Old, Value), call_cleanup(with(Settings, Goal), set_portray_text(Key, Old)).

law(( member(X, [`hello`, `a b!`, `ab`, [], f(`hello`, "s", [1, 2, 3], [abc]), [`hello`, `world`],
     [0'a, 0'b, 0'c, x], [0'a, 0'b, 0'c, 1], [0'a, 0'b, 0'c, 0xe9], [0'a, 0'b, 0'c|x], `a\nb\tc\rd`,
     `q``q"`]), printed(X, S) ), S,
    ["`hello`", "`a b!`", "[97,98]", "[]", "f(`hello`,\"s\",[1,2,3],[abc])", "[`hello`,`world`]",
     "[97,98,99,x]", "[97,98,99,1]", "[97,98,99,233]", "[97,98,99|x]", "`a\\nb\\tc\\rd`", "`q\\`q\"`"]).
/* An open list is shown with its end. A variable in it is no text. */
law(( printed([0'a, 0'b, 0'c|_], S), sub_string(S, 0, 6, _, A), printed([0'a, 0'b, 0'c, _], T),
     sub_string(T, 0, 11, _, B) ), A-B, ["`abc|_"-"[97,98,99,_"]).
/* Only print/1 and what prints like it shows text. */
law(( with_output_to(string(S), ( write(`abc`), writeq(`abc`), write_canonical(`abc`),
     format("~w~q~p", [`abc`, `abc`, `abc`]) )) ), S,
    ["[97,98,99][97,98,99][97,98,99][97,98,99][97,98,99]`abc`"]).
law(( with_output_to(string(S), write_term(f(`abc`), [portray(true)])) ), S, ["f(`abc`)"]).

/* portray_text/1 and set_portray_text/2,3 */
law(( portray_text(false), printed(`hello`, A), portray_text(true), printed(`hello`, B) ), A-B,
    ["[104,101,108,108,111]"-"`hello`"]).
law(( member(K, [enabled, min_length, ellipsis]), set_portray_text(K, V, V) ), K-V,
    [enabled-true, min_length-3, ellipsis-30]).
law(( member(N, [0, 1, 5, 6]), with([min_length=N], maplist(printed, [[], `a`, `hello`], Ss)) ), N-Ss,
    [0-["``", "`a`", "`hello`"], 1-["[]", "`a`", "`hello`"], 5-["[]", "[97]", "`hello`"],
     6-["[]", "[97]", "[104,101,108,108,111]"]]).
law(( member(N, [0, 5, 7, 25, 26]), with([ellipsis=N], printed(`abcdefghijklmnopqrstuvwxyz`, S)) ), N-S,
    [0-"`...vwxyz`", 5-"`...vwxyz`", 7-"`ab...vwxyz`", 25-"`abcdefghijklmnopqrst...vwxyz`",
     26-"`abcdefghijklmnopqrstuvwxyz`"]).
law(( length(L, 50000), maplist(=(0'x), L), printed(L, S) ), S,
    ["`xxxxxxxxxxxxxxxxxxxxxxxxx...xxxxx`"]).
law(( member(G, [portray_text(maybe), portray_text(_), set_portray_text(other, 1),
     set_portray_text(_, 1), set_portray_text(min_length, a), set_portray_text(ellipsis, -1)]),
     catch(G, error(E, _), true) ), E,
    [type_error(boolean, maybe), instantiation_error, domain_error(portray_text_option, other),
     domain_error(portray_text_option, _), type_error(nonneg, a), type_error(nonneg, -1)]).

/* The quotes are those that make a list of codes, if there are any. */
law(( set_prolog_flag(back_quotes, string), printed([0'a, 0'", 0'`], S),
     set_prolog_flag(back_quotes, codes), printed([0'a, 0'", 0'`], T) ), S-T,
    ["\"a\\\"`\""-"`a\"\\``"]).

/* A program may name more characters of text. */
:- multifile portray_text:is_text_code/1.
portray_text:is_text_code(0x3b1).
law(( printed([0'a, 0x3b1, 0'b], S), printed([0'a, 0x3b2, 0'b], T) ), S-T, ["`aαb`"-"[97,946,98]"]).

:- initialization(( check_laws(printed_text), halt )).
