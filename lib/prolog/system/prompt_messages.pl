/* The messages of the prompt. */
:- module(system_prompt_messages, ['$prompt_message'//1]).
:- autoload(library(lists)).
:- autoload(library(wfs), [delays_residual_program/2]).
:- autoload(library(listing), [portray_clause/3]).

/* '$prompt_message'(+Term): the lines of a message of the prompt; fails for
 * other terms. */
'$prompt_message'(query(Query)) --> { nonvar(Query) }, query(Query).
'$prompt_message'(if_tty(Lines)) -->
    (   { stream_property(user_input, tty(true)), stream_property(user_output, tty(true)) }
    ->  [ at_same_line ], Lines
    ;   []
    ).
'$prompt_message'(no_action(Code)) --> [ 'Unknown action: ~c (h for help)'-[Code], nl ].
'$prompt_message'(dwim_correct(Text)) -->
    [ ansi(warning, 'Correct to: ', []), ansi(code, '~q', [Text]), ansi(warning, '? ', []), flush ].
'$prompt_message'(dwim_undefined(Goal, Others)) -->
    { goal_name(Goal, Name) },
    [ 'Unknown procedure: ', ansi(code, '~q', [Name]), nl,
      '    However, there are definitions for:' ],
    definitions(Others).
'$prompt_message'(break(begin, Level)) --> [ 'Break level ~d'-[Level] ].
'$prompt_message'(break(end, Level)) --> [ 'Exit break level ~d'-[Level] ].
'$prompt_message'(history(What)) --> { nonvar(What) }, history(What).
'$prompt_message'(ansi(no_xterm_get_colour)) -->
    [ 'Terminal claims to be xterm compatible,', nl, 'but does not report colour info' ].

query(yes([], true, []-[])) --> !, [ ansi(truth(true), 'true.', []) ], after_answer.
query(yes(Bindings, Truth, Goals-Hidden)) --> answer(Bindings, Truth, Goals, Hidden, end), after_answer.
query(yes(Truth, Goals-Hidden)) --> answer([], Truth, Goals, Hidden, open), after_answer.
query(more([], true, []-[])) --> !, [ ansi(truth(true), 'true ', []), flush ].
query(more(Bindings, Truth, Goals-Hidden)) --> answer(Bindings, Truth, Goals, Hidden, open), [ ' '-[], flush ].
query(no) --> [ ansi(truth(false), 'false.', []) ], after_answer.
query(done) --> after_answer.
query(eof) --> [ nl ].
query(action) --> [ 'Action? '-[], flush ].
query(confirm) --> [ 'Please answer ''y'' or ''n''? '-[], flush ].
query(help) -->
    [ ansi(bold, '  Possible actions:', []), nl,
      '  ; (n,r,space,TAB): redo              | . (c,a,RET): stop'-[], nl,
      '  w:                 write             | p:           print'-[], nl,
      '  +:                 max_depth*5       | -:           max_depth//5'-[], nl,
      '  b:                 break             | h (?):       help'-[], nl, nl ].

after_answer --> { current_prolog_flag(toplevel_extra_white_line, false) }, !, [ eol ].
after_answer --> [ eol, '~N'-[] ].

/* The answer: bindings, then the goals that are left, one on each line. An answer that
 * is not true but undefined has the rules that leave it so before it, or, if a flag
 * does not want them, just this word. */
answer(Bindings, Truth, Goals, Hidden, End) -->
    { write_options(Options) },
    (   { Truth == true } -> { WithTruth = Goals }
    ;   { current_prolog_flag(toplevel_list_wfs_residual_program, false) }
    ->  { append(Goals, [undefined], WithTruth) }
    ;   residual_program(Truth), { append(Goals, [Truth], WithTruth) }
    ),
    { append(Bindings, WithTruth, Parts) },
    parts(Parts, Hidden, [priority(699), partial(true)|Options], [priority(999)|Options], End).

residual_program(Truth) -->
    { '$current_typein_module'(Module), delays_residual_program(Module:Truth, Module:Program) },
    (   { Program == [] } -> []
    ;   [ ansi(comment, '% WFS residual program', []), nl ],
        [ ansi(wfs(residual_program), '~@', [system_prompt_messages:list_clauses(Program)]) ]
    ).

:- public list_clauses/1.
list_clauses(Clauses) :-
    current_output(Out),
    forall(member(Clause, Clauses),
           portray_clause(Out, Clause, [indent(4), portray(true), spacing(next_argument)])).

/* Who asks for portray wants the names of variables, too. */
write_options(Options) :-
    (   current_prolog_flag(answer_write_options, Set) -> true ; Set = []   ),
    (   memberchk(portrayed(true), Set) -> Set1 = [portray(true)|Set] ; Set1 = Set   ),
    (   memberchk(portray(true), Set1), \+ memberchk(numbervars(_), Set1)
    ->  Options = [numbervars(true)|Set1]
    ;   Options = Set1
    ).

parts([], Hidden, _, Options, End) --> hidden(Hidden, Options, End).
parts([Part|Parts], Hidden, Value, Goal, End) -->
    { Parts == [], Hidden == [] -> Last = End ; Last = more },
    part(Part, Value, Goal, Last),
    parts(Parts, Hidden, Value, Goal, End).

hidden([], _, _) --> [].
hidden([Goal|Goals], Options, End) -->
    [ ansi(comment, '% with pending residual goals', []), nl ],
    parts([Goal|Goals], [], Options, Options, End).

part(binding(Names, Value, Equations), Options, _, Last) --> !,
    names(Names), value(Equations, Value, Options, Last).
part(Goal, _, Options, Last) --> text(Goal, Options, Last).

names([Name]) --> !, name(Name), [ ' = '-[] ].
names([Name|Names]) -->
    { Names = [Next|_] },
    name(Name), [ ' = '-[] ], name(Next), [ ', '-[] ],
    names(Names).

name(Name) --> [ ansi(binding(name), '~w', [Name]) ].

value([], Value, Options, Last) --> text(Value, Options, Last).
value([Equation|Equations], Value, Options, Last) -->
    [ '~W'-[Value, Options], ', ', ansi(comment, '% where', []), nl ],
    equations(Equations, Equation, Options, Last).

equations([], Name=Value, Options, Last) -->
    [ '    ~w = '-[Name] ], text(Value, Options, Last).
equations([Next|Equations], Name=Value, Options, Last) -->
    [ '    ~w = '-[Name] ], text(Value, Options, more),
    equations(Equations, Next, Options, Last).

/* The full stop must not become a part of what stands before it. */
text(Term, Options, end) -->
    { format(string(Text), '~W', [Term, Options]),
      (   sub_string(Text, _, 1, 0, Last), char_type(Last, prolog_symbol) -> Stop = ' .' ; Stop = '.'   ) },
    [ '~w'-[Text], Stop-[] ].
text(Term, Options, open) --> [ '~W'-[Term, Options] ].
text(Term, Options, more) --> [ '~W'-[Term, Options], (',')-[], nl ].

goal_name(Module:Goal, Name) :- !,
    functor(Goal, F, N),
    (   Module == user -> Name = F/N ; Name = Module:F/N   ).
goal_name(Goal, F/N) :- functor(Goal, F, N).

definitions([]) --> [].
definitions([Goal|Goals]) -->
    [ nl, '        ' ], '$definition'(Goal), definitions(Goals).

history(no_event) --> [ '! No such event' ].
history(no_history) --> [ '! event history not supported in this version' ].
history(help(Show, Help)) -->
    [ 'History Commands:', nl,
      '    !!.              Repeat last query', nl,
      '    !nr.             Repeat query numbered <nr>', nl,
      '    !str.            Repeat last query starting with <str>', nl,
      '    !?str.           Repeat last query holding <str>', nl,
      '    ^old^new.        Substitute <old> into <new> of last query', nl,
      '    !nr^old^new.     Substitute in query numbered <nr>', nl,
      '    !str^old^new.    Substitute in query starting with <str>', nl,
      '    !?str^old^new.   Substitute in query holding <str>', nl,
      '    ~w.~21|Show history list'-[Show], nl,
      '    ~w.~21|Show this list'-[Help], nl, nl ].
