/* Macros: #define(Name, Term) stands before its uses, and #Name in the text below becomes Term. */
:- module(macros, [
    macro_position/1, include_macros/3, expand_macros/5, op(10, fx, #)]).
:- autoload(library(error), [existence_error/2]).
:- autoload(library(readutil), [read_file_to_string/3]).
:- multifile prolog:error_message//1.

/* include_macros(+Module, +Macro, -Term): what a macro of the module stands for. The macros are the
 * rules of its predicate '$macro'/2, and none is tried that would bind a variable of Macro. */
include_macros(Module, Macro, Term) :-
    current_predicate(Module:'$macro'/2),
    catch(Module:'$macro'(Macro, Term0), Error, no_rule(Error, Macro)), !, Term = Term0.
no_rule(error(existence_error(matching_rule, Goal), _), Macro) :-
    strip_module(Goal, _, '$macro'(Macro1, _)), Macro1 =@= Macro, !, fail.
no_rule(Error, _) :- throw(Error).

/* ----- Definitions ----- */

definition((#define(Macro, Term) :- Body), _, [Rule]) :- macro(Macro), !,
    Rule = ('$macro'(Macro, Value), Body => Value = Term).
definition(#define(Macro, Term), _, [Rule]) :- macro(Macro), !,
    Rule = ('$macro'(Macro, Value) => Value = Term).
definition(#import(File), Module, [Rule]) :-
    use_module(Module:File, []),
    absolute_file_name(File, Path, [file_type(prolog), access(read)]),
    module_property(Other, file(Path)), !,
    Rule = ('$macro'(Macro, Value), macros:include_macros(Other, Macro, Term) => Value = Term).
macro(Macro) :- callable(Macro), Macro \= define(_, _), Macro \= import(_).

/* The first definition in a module also adds the rule that replaces macros in the terms below it. */
with_expansion(Module, Rules, Clauses) :-
    (   clause(Module:term_expansion(_, _, _, _), macros:expand_macros(Module, _, _, _, _))
    ->  Clauses = Rules
    ;   Clauses = [ (:- dynamic(term_expansion/4)), (:- multifile(term_expansion/4)),
                    (:- discontiguous('$macro'/2)),
                    ( term_expansion(Term0, Place0, Term, Place) :-
                          macros:expand_macros(Module, Term0, Term, Place0, Place) )
                  | Rules ]
    ).

/* ----- Uses ----- */

/* expand_macros(+Module, +Term0, -Term, ?Place0, -Place) fails if there is nothing to replace. */
expand_macros(Module, Term0, Term, Place0, Place) :-
    prolog_load_context(module, Module), \+ defines(Term0), holds_macro(Term0), !,
    replaced(Term0, Place0, Module, Term, Place), Term \== Term0.
defines(Term) :-
    nonvar(Term), ( Term = (Head :- _) -> nonvar(Head) ; Head = Term ), Head = #(What), nonvar(What),
    ( What = define(_, _) ; What = import(_) ), !.

holds_macro(Term) :- compound(Term), holds_macro_(Term).
holds_macro_(#(Macro)) :- callable(Macro), !.
holds_macro_([Head|Tail]) :- !, ( holds_macro(Head) -> true ; holds_macro(Tail) ).
holds_macro_(Term) :- arg(_, Term, Argument), holds_macro(Argument), !.

replaced(Term, Place, _, Term, Place) :- \+ compound(Term), !.
replaced(#(Macro0), Place0, Module, Term, Place) :- callable(Macro0), !,
    ( nonvar(Place0), Place0 = term_position(_, _, _, _, [Inner]) -> true ; true ),
    replaced(Macro0, Inner, Module, Macro, _),
    b_setval('$macro_place', Inner),
    ( callable(Macro), include_macros(Module, Macro, Term0) -> true ; existence_error(macro, Macro0) ),
    b_setval('$macro_place', []),
    replaced(Term0, _, Module, Term, _),
    ( atomic(Term), nonvar(Inner) -> edges(Inner, From, To), Place = From-To ; true ).
replaced([Head0|Tail0], Place0, Module, [Head|Tail], Place) :- !,
    list_places(Place0, HeadPlace0, HeadPlace, TailPlace0, TailPlace, Place),
    replaced(Head0, HeadPlace0, Module, Head, HeadPlace),
    replaced(Tail0, TailPlace0, Module, Tail, TailPlace).
replaced(Term0, Place0, Module, Term, Place) :- is_dict(Term0), !,
    dict_pairs(Term0, Tag, Pairs0), replaced(Pairs0, _, Module, Pairs, _), dict_pairs(Term, Tag, Pairs),
    Place = Place0.
replaced(Term0, Place0, Module, Term, Place) :-
    compound_name_arguments(Term0, Name, Arguments0), places(Place0, Places0, Places, Place),
    each_replaced(Arguments0, Places0, Module, Arguments, Places),
    compound_name_arguments(Term, Name, Arguments).
each_replaced([], _, _, [], []).
each_replaced([Term0|Terms0], [Place0|Places0], Module, [Term|Terms], [Place|Places]) :-
    replaced(Term0, Place0, Module, Term, Place), each_replaced(Terms0, Places0, Module, Terms, Places).

/* The places of the arguments, and the place of the term with others. */
places(Place, _, _, _) :- var(Place), !.
places(term_position(From, To, Start, End, Places0), Places0, Places,
       term_position(From, To, Start, End, Places)) :- !.
places(brace_term_position(From, To, Place0), [Place0], [Place],
       brace_term_position(From, To, Place)) :- !.
places(parentheses_term_position(From, To, Place0), Places0, Places,
       parentheses_term_position(From, To, Place)) :- !, places(Place0, Places0, Places, Place).
places(Place, _, _, Place).
list_places(Place, _, _, _, _, _) :- var(Place), !.
list_places(list_position(From, To, [Head0|Heads0], Tail0), Head0, Head,
            list_position(From, To, Heads0, Tail0), list_position(_, _, Heads, Tail),
            list_position(From, To, [Head|Heads], Tail)) :- !.
list_places(Place, _, _, _, _, Place).
edges(From-To, From, To) :- !.
edges(Place, From, To) :- compound(Place), arg(1, Place, From), arg(2, Place, To), integer(From).

/* ----- Where a macro stands ----- */

macro_position(Position) :-
    (   nb_current('$macro_place', Place), nonvar(Place), Place \== [], edges(Place, From, _),
        prolog_load_context(source, File)
    ->  catch(read_file_to_string(File, Text, []), error(_, _), Text = ""),
        sub_string(Text, 0, From, _, Before), split_string(Before, "\n", "", Lines),
        length(Lines, Line), last_length(Lines, Column), Position = File:Line:Column
    ;   Position = (-):0:0
    ).
last_length([Line], Length) :- !, string_length(Line, Length).
last_length([_|Lines], Length) :- last_length(Lines, Length).

prolog:error_message(existence_error(macro, Macro)) -->
    { macro_position(File:Line:Column), Column1 is Column+1 },
    ( { File == (-) } -> [] ; [ '~w:~w:~w: '-[File, Line, Column1] ] ),
    [ 'Failed to expand macro: ~p'-[Macro] ].

/* ----- The text of a program ----- */

:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion(#(Definition), Clauses) :-
    prolog_load_context(module, Module), macros:definition(#(Definition), Module, Rules),
    macros:with_expansion(Module, Rules, Clauses).
system:term_expansion((#(Definition) :- Body), Clauses) :-
    prolog_load_context(module, Module), macros:definition((#(Definition) :- Body), Module, Rules),
    macros:with_expansion(Module, Rules, Clauses).
