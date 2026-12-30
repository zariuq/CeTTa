:- module(lazy_lists, [lazy_list/2, lazy_list/3, lazy_list_materialize/1, lazy_list_length/2,
                       lazy_get_codes/4, lazy_read_terms/4, lazy_read_lines/4,
                       lazy_findall/3, lazy_findall/4, lazy_engine_next/4,
                       lazy_list_iterator/4, lazy_message_queue/4]).
:- autoload(library(error)).
:- autoload(library(lists), [append/3]).
:- autoload(library(option), [option/3, select_option/4]).
:- autoload(library(readutil), [read_line_to_string/2]).
:- meta_predicate lazy_list(2, -), lazy_list(3, +, -), lazy_findall(?, 0, -), lazy_findall(+, ?, 0, -).

/* A list whose end is a variable that calls Next when something is unified
 * with it. The attribute of that variable is more(Next, Slice), or
 * more(Next, State, Slice) if Next goes from state to state. Slice is what
 * Next has given at the first look, for the looks after backtracking. */
lazy_list(Next, List) :- put_attr(List, lazy_lists, more(Next, _)).
lazy_list(Next, State, List) :- put_attr(List, lazy_lists, more(Next, State, _)).

attr_unify_hook(End, List) :-
    functor(End, more, Last), arg(Last, End, Known),
    ( nonvar(Known) -> true ; slice(End, Slice), nb_linkarg(Last, End, Slice) ),
    arg(Last, End, List).
slice(more(Next, _), Slice) :-
    call(Next, Slice, Rest), !, ( Rest == [] -> true ; lazy_list(Next, Rest) ).
slice(more(Next, State, _), Slice) :-
    call(Next, State, Later, X), !, Slice = [X|Rest], lazy_list(Next, Later, Rest).
slice(more(_, _, _), []).

attribute_goals(End) --> {get_attr(End, lazy_lists, More)}, goal(More, End).
goal(more(Next, _), End) --> [lazy_list(Next, End)].
goal(more(Next, State, _), End) --> [lazy_list(Next, State, End)].

lazy_list_materialize(List) :- '$skip_list'(_, List, End), ends(End, 0, _).
lazy_list_length(List, Length) :- '$skip_list'(N, List, End), ends(End, N, All), Length = All.
ends(End, N, N) :- End == [], !.
ends(End, N0, N) :- attvar(End), !,
    once(( End = [] ; End = [_|_] )), '$skip_list'(More, End, Rest),
    N1 is N0+More, ends(Rest, N1, N).
ends(End, _, _) :- must_be(list, End).

/* What a list of these reads from a stream at a time. */
lazy_get_codes(Stream, Max, Codes, Rest) :-
    must_be(integer, Max), read_string(Stream, Max, Text),
    string_length(Text, N), ( N < Max -> Rest = [] ; true ),
    string_codes(Text, Read), append(Read, Rest, Codes).
lazy_read_terms(Stream, Options, Terms, Rest) :-
    select_option(chunk(Max), Options, Reading, 10), number_of_elements(Max),
    chunk(Max, Stream, term(Reading), Terms, Rest).
lazy_read_lines(Stream, Options, Lines, Rest) :-
    option(chunk(Max), Options, 10), must_be(positive_integer, Max),
    option(as(Type), Options, string), must_be(oneof([atom,string,codes,chars]), Type),
    chunk(Max, Stream, line(Type), Lines, Rest).
number_of_elements(N) :-
    must_be(integer, N), ( N >= 0 -> true ; domain_error(not_less_than_zero, N) ).
chunk(0, _, _, Xs, Rest) :- !, Xs = Rest.
chunk(N, Stream, What, Xs, Rest) :-
    take(What, Stream, X),
    ( X == end_of_file -> Xs = [], Rest = [] ; Xs = [X|Ys], N1 is N-1, chunk(N1, Stream, What, Ys, Rest) ).
take(term(Options), Stream, Term) :- read_term(Stream, Term, Options).
take(line(Type), Stream, Line) :-
    read_line_to_string(Stream, Text), ( Text == end_of_file -> Line = Text ; text(Type, Text, Line) ).
text(string, Text, Text).
text(atom, Text, Atom) :- atom_string(Atom, Text).
text(codes, Text, Codes) :- string_codes(Text, Codes).
text(chars, Text, Chars) :- string_chars(Text, Chars).

/* The messages of a queue. The list ends when none comes in time, by the options of
 * thread_get_message/3, which can include chunk(Max). */
lazy_message_queue(Queue, Options, Messages, Rest) :-
    select_option(chunk(Max), Options, Getting, 1), number_of_elements(Max),
    messages(Max, Queue, Getting, Messages, Rest).
messages(0, _, _, Xs, Rest) :- !, Xs = Rest.
messages(N, Queue, Options, Xs, Rest) :-
    (   thread_get_message(Queue, X, Options)
    ->  Xs = [X|Ys], N1 is N-1, messages(N1, Queue, Options, Ys, Rest)
    ;   Xs = [], Rest = []
    ).

/* The answers of a goal that runs in an engine, Max at a time. */
lazy_findall(Template, Goal, Answers) :- lazy_findall(1, Template, Goal, Answers).
lazy_findall(Max, Template, Goal, Answers) :-
    engine_create(Template, Goal, Engine), lazy_list(lazy_engine_next(Engine, Max), Answers).
lazy_engine_next(Engine, Max, Xs, Rest) :- number_of_elements(Max), answers(Max, Engine, Xs, Rest).
answers(0, _, Xs, Rest) :- !, Xs = Rest.
answers(N, Engine, Xs, Rest) :-
    (   engine_next(Engine, X) -> Xs = [X|Ys], N1 is N-1, answers(N1, Engine, Ys, Rest)
    ;   Xs = [], Rest = []
    ).

/* :- lazy_list_iterator(Iterator, Next, Get, End). defines a predicate that lazy_list/2 can use. Its
 * arguments are those of Iterator, how many elements it is to add at most, the list and the open end of
 * the list. An element is Next after a proof of Get. The list ends where Get fails or End is true. */
lazy_list_iterator(Iterator, Next, Get, End) :-
    throw(error(context_error(nodirective, lazy_list_iterator(Iterator, Next, Get, End)), _)).

:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion((:- lazy_list_iterator(Iterator, Next, Get, End)), Clauses) :-
    lazy_lists:iterator(Iterator, Next, Get, End, Clauses).

iterator(Iterator, Next, Get, End, [(Head :- succ(Before, Count), !, Step), Last]) :-
    added(Iterator, [Count, List, Rest], Head),
    added(Iterator, [Before, Others, Rest], Again),
    Step = ( Get, \+ End -> List = [Next|Others], Again ; List = [], Rest = [] ),
    general(Iterator, General),
    added(General, [_, Open, Open], Last).

added(Iterator, _, _) :- var(Iterator), !, instantiation_error(Iterator).
added(M:Iterator, More, M:Goal) :- !, added(Iterator, More, Goal).
added(Iterator, More, Goal) :- atom(Iterator), !, compound_name_arguments(Goal, Iterator, More).
added(Iterator, More, Goal) :-
    must_be(compound, Iterator), compound_name_arguments(Iterator, Name, First),
    append(First, More, All), compound_name_arguments(Goal, Name, All).

general(M:Iterator, M:General) :- !, general(Iterator, General).
general(Iterator, General) :- atom(Iterator), !, General = Iterator.
general(Iterator, General) :-
    compound_name_arity(Iterator, Name, Arity), compound_name_arity(General, Name, Arity).
