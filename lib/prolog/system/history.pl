/* Terms that are typed at a prompt, where commands can refer to earlier ones. As
 * in SWI-Prolog no earlier ones are kept, so nothing is found for them. */
:- module(system_history, [read_term_with_history/2]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- autoload(library(option)).

read_term_with_history(Term, Options0) :-
    (   is_dict(Options0) -> dict_options(Options0, Options) ; Options = Options0   ),
    '$skip_list'(_, Options, End),
    must_be(list, End),
    '$current_typein_module'(Typein),
    given(module, Options, Typein, Module),
    must_be(atom, Module),
    given(input, Options, user_input, Stream),
    given(prompt, Options, '~! ?-', Template),
    given(show, Options, history, Show),
    given(show, Options, '!history', Shown),
    given(help, Options, '!help', Help),
    numbered(Template, Prompt),
    (   memberchk(variable_names(Names), Options) -> true ; true   ),
    typed(typing(Stream, Prompt, Module, commands(Show, Shown, Help)), Term, Names).

given(Name, Options, Default, Value) :-
    functor(Option, Name, 1),
    (   memberchk(Option, Options), arg(1, Option, Given), nonvar(Given) -> Value = Given
    ;   Value = Default
    ).

/* The first ~! of a prompt is the number of the event, which is always the
 * first one. */
numbered(Template, Prompt) :-
    atom_codes(Template, Codes),
    atom_codes(Atom, Codes),
    (   sub_atom(Atom, Before, 2, _, '~!')
    ->  sub_atom(Atom, 0, Before, _, Start),
        After is Before+2, sub_atom(Atom, After, _, 0, End),
        atomic_list_concat([Start, 1, End], Prompt)
    ;   Prompt = Atom
    ).

/* It reads on after a mistake, after a command, and until Term is matched. */
typed(Typing, Term, Names) :-
    Typing = typing(Stream, Prompt, Module, Commands),
    prompt1(Prompt),
    (   correct('$query_text'(Stream, Module, Text))
    ->  (   Text == end_of_file -> Term = Text, Names = []
        ;   \+ command(Text, Commands),
            \+ refers(Text),
            correct('$text_query'(Text, Term0, [module(Module), variable_names(Names0)])),
            correct(( nonvar(Term0) -> true ; instantiation_error(Term0) )),
            Term-Names = Term0-Names0
        ->  true
        ;   typed(Typing, Term, Names)
        )
    ;   typed(Typing, Term, Names)
    ).

correct(Goal) :-
    catch(Goal, error(Error, Context), true),
    (   var(Error) -> true
    ;   Error = syntax_error(_) -> print_message(error, error(Error, Context)), fail
    ;   Error == instantiation_error -> print_message(error, error(Error, Context)), fail
    ;   throw(error(Error, Context))
    ).

command(Text, commands(Show, Shown, Help)) :-
    (   atom(Show), atom_string(Show, Text) -> print_message(query, history(no_history))
    ;   atom(Help), atom_string(Help, Text) -> print_message(help, history(help(Shown, Help)))
    ).

/* !! and an exclamation mark before a word or a number, outside quotes. */
refers(Text) :-
    string_codes(Text, Codes),
    reference(Codes, Rest),
    (   Rest = [0'!|_] -> print_message(query, history(no_event))
    ;   word(Rest, Word),
        (   Word = [First|_], between(0'0, 0'9, First) -> number_codes(_, Word) ; true   )
    ),
    print_message(query, history(no_event)).

reference([Code|Codes], Rest) :-
    (   Code == 0'!, Codes = [Next|_], ( Next == 0'! ; code_type(Next, alnum) ) -> Rest = Codes
    ;   ( Code == 0'' ; Code == 0'" ) -> quoted(Codes, Code, Codes1), reference(Codes1, Rest)
    ;   reference(Codes, Rest)
    ).

quoted([Code|Codes], Quote, Rest) :-
    (   Code == Quote -> Rest = Codes
    ;   Code == 0'\\, Codes = [_|Codes1] -> quoted(Codes1, Quote, Rest)
    ;   quoted(Codes, Quote, Rest)
    ).

word([Code|Codes], Word) :-
    (   code_type(Code, alnum) -> Word = [Code|Word1], word(Codes, Word1) ; Word = []   ).
word([], []).
