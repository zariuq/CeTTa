/* Quotation syntax is selected by the reader. Each declared predicate
 * runs once, after all variable names of the sentence are available. */
:- module(quasi_quotations,[quasi_quotation_syntax/1,
                            with_quasi_quotation_input/3,
                            phrase_from_quasi_quotation/2,
                            quasi_quotation_syntax_error/1]).
:- meta_predicate quasi_quotation_syntax(4),with_quasi_quotation_input(+, -, 0),
                  phrase_from_quasi_quotation(//, +).
:- autoload(library(error),[must_be/2]).
:- thread_local input/1.

quasi_quotation_syntax(Spec) :-
    strip_module(Spec,Module,Name),must_be(atom,Name),
    '$quotation_syntax'(Module,Name).

% Keep the original variable identities and sentence order. An occurrence
% inside a compound argument does not name a placeholder on its own.
'$quotation_names'([],_,[]).
'$quotation_names'([Name=Var|Names],Args,Visible) :-
    ( named_argument(Args,Var) -> Visible=[Name=Var|Rest] ; Visible=Rest ),
    '$quotation_names'(Names,Args,Rest).

named_argument([X|Xs],V) :- ( X==V -> true ; named_argument(Xs,V) ).

'$expand_quotations'(_,[]).
'$expand_quotations'(Module,[quasi_quotation(Syntax,Content,Names,Result)|Rest]) :-
    strip_module(Module:Syntax,Context,Head),
    ( atom(Head) -> Name=Head,Args=[] ; compound_name_arguments(Head,Name,Args) ),
    ( call(Context:Name,Content,Args,Names,Result) -> true
    ; Content='$quotation'(_,'$stream_position'(N,L,C,_)),
      throw(error(syntax_error(quasi_quote_parser_failed),stream(user_input,L,C,N))) ),
    '$expand_quotations'(Module,Rest).

with_quasi_quotation_input(Content,Stream,Goal) :-
    must_be(nonvar,Content),Content='$quotation'(Text,Position),string(Text),
    setup_call_cleanup('$open_quotation'(Text,Stream),
                       parse(Stream,Position,Goal),
                       close(Stream)).

parse(Stream,Position,Goal) :-
    set_stream_position(Stream,Position),
    setup_call_cleanup(asserta(input(Stream),Ref),
                       ( call(Goal) -> true
                       ; quasi_quotation_syntax_error(quasi_quotation_parser_failed) ),
                       erase(Ref)).

quasi_quotation_syntax_error(Error) :-
    input(Stream),!,
    stream_property(Stream,position('$stream_position'(N,L,C,_))),
    throw(error(syntax_error(Error),stream(Stream,L,C,N))).

phrase_from_quasi_quotation(Grammar,Content) :-
    with_quasi_quotation_input(Content,S,
        ( read_string(S,_,Text),string_codes(Text,Codes),phrase(Grammar,Codes) )).
