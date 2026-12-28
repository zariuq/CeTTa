/* The prompt: queries are read, run and answered until the end of the input. */
:- module(system_toplevel, [(prolog)/0, (break)/0, (abort)/0, residual_goals/1, '$repl'/0]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(error)).
:- autoload(library(ansi_term)).
:- meta_predicate residual_goals(:).
:- multifile user:expand_query/4, user:expand_answer/2.
:- dynamic user:expand_query/4, user:expand_answer/2.
/* Goals that a program adds to those that are left after an answer. */
:- dynamic adds_residual_goals/1.

:- create_prolog_flag(toplevel_prompt, '~m~d~l~! ?- ', [type(atom), keep(true)]).
:- create_prolog_flag(toplevel_mode, backtracking, [type(atom), keep(true)]).
:- create_prolog_flag(toplevel_print_anon, false, [type(boolean), keep(true)]).
:- create_prolog_flag(toplevel_name_variables, true, [type(boolean), keep(true)]).
:- create_prolog_flag(toplevel_print_factorized, false, [type(boolean), keep(true)]).
:- create_prolog_flag(toplevel_residue_vars, false, [type(boolean), keep(true)]).
:- create_prolog_flag(toplevel_extra_white_line, true, [type(boolean), keep(true)]).
:- create_prolog_flag(toplevel_var_size, 1000, [type(integer), keep(true)]).
:- create_prolog_flag(prompt_alternatives_on, determinism, [type(atom), keep(true)]).
:- create_prolog_flag(debug_on_error, true, [type(boolean), keep(true)]).
:- create_prolog_flag(answer_write_options,
                      [quoted(true), portray(true), max_depth(10), spacing(next_argument)],
                      [type(term), keep(true)]).
:- create_prolog_flag(print_write_options,
                      [portray(true), quoted(true), numbervars(true)],
                      [type(term), keep(true)]).

/* What the command does that starts a prompt. It fails if a goal of at_halt/1
 * has cancelled the end that a query asked for. */
'$repl' :-
    version,
    prolog,
    print_message(informational, halt).

abort :- throw(unwind(abort)).

prolog :- level.

break :- level.

/* A prompt within a prompt has a level, which a program sees in the flag
 * break_level. A prompt starts with the streams of the user as the current ones
 * and leaves those that it found. */
level :-
    (   current_prolog_flag(break_level, Outer) -> Level is Outer+1 ; Level = 0   ),
    current_input(In), current_output(Out),
    catch(setup_call_cleanup(enter(Level), \+ \+ queries, leave(Level, In, Out)),
          unwind(halt(Status)), '$unwound'),
    (   nonvar(Status) -> may_end(Status), '$end'(Status)
    ;   Level > 0 -> print_message(informational, break(end, Level))
    ;   true
    ).

/* The program ends at the prompt where halt/1 was called, and nothing around a goal
 * that started this prompt is done any more. If a goal of at_halt/1 cancels the end,
 * only this prompt ends, and fails. */
may_end(Status) :- ( current_module(system_halting) -> '$run_at_halt'(Status) ; true ).

enter(Level) :-
    set_input(user_input), set_output(user_output),
    create_prolog_flag(break_level, Level, [type(integer)]),
    (   current_prolog_flag(signals, false) -> true ; on_signal(int, _, debug)   ),
    (   Level > 0 -> print_message(informational, break(begin, Level)) ; true   ).

leave(Level, In, Out) :-
    if_open(set_input(In)), if_open(set_output(Out)),
    (   Level > 0 -> Outer is Level-1, create_prolog_flag(break_level, Outer, [type(integer)])
    ;   '$remove_flag'(break_level)
    ).

if_open(Goal) :- catch(Goal, error(existence_error(_, _), _), true).

/* A query leaves nothing behind but its side effects, unless the flag
 * toplevel_mode is recursive: then its bindings and what else is undone on
 * backtracking stay as long as the prompt. */
queries :-
    (   current_prolog_flag(toplevel_mode, recursive)
    ->  (   one_query(More) -> true ; More = true   ),
        (   More == true -> queries ; true   )
    ;   \+ ( one_query(More), More == false ) -> queries
    ;   true
    ).

/* one_query(-More): More is false at the end of the input. */
one_query(More) :-
    catch(query(More), Ball, '$unwound'),
    (   var(Ball) -> true ; mishap(Ball), fail   ).

mishap(Ball) :-
    (   Ball = unwind(abort)
    ->  catch(told_of_abort, Ball1, '$unwound'),
        (   var(Ball1) -> print_message(informational, Ball)
        ;   Ball1 = unwind(abort) -> true
        ;   print_message(error, unhandled_exception(Ball1))
        ),
        (   stream_property(user_input, tty(true)) -> read_pending_codes(user_input, _, [])
        ;   true
        )
    ;   nonvar(Ball), Ball = in_text(Error) -> print_message(error, Error)
    ;   Ball = unwind(_) -> throw(Ball)
    ;   current_prolog_flag(debug_on_error, true), nonvar(Ball), Ball = error(Error, Context)
    ->  (   nonvar(Context), Context = context(toplevel, Text)
        ->  print_message(error, error(Error, context(_, Text)))
        ;   print_message(error, Ball)
        )
    ;   print_message(error, unhandled_exception(Ball))
    ).

% There are goals for it only if the library of prolog_listen/2 is loaded.
told_of_abort :- (   current_module(system_listen) -> '$event'(abort, []) ; true   ).

query(More) :-
    '$current_typein_module'(Module),
    read_query(Module, Query, Names),
    (   Query == end_of_file
    ->  print_message(query, query(eof)), More = false
    ;   More = true,
        run(Query, Module, Names)
    ).

/* What is wrong with the text of a query is no error of the query. */
read_query(Module, Query, Names) :-
    prompt_text(Module, Prompt),
    catch(read_text(Prompt, Module, Query0, Names0), Error, throw(in_text(Error))),
    catch('$with_old_answers'(Query0, Names0, Query1, Names1), Error, throw(in_text(Error))),
    catch(expanded(Query1, Names1, Query, Names), Error, throw(in_text(Error))),
    (   var(Query) -> throw(in_text(error(instantiation_error, _))) ; true   ).

/* A variable of a query is there before the terms that hold it. So it stays as
 * it is when an argument of such a term is assigned. */
read_text(Prompt, Module, Query, Names) :-
    (   stream_property(user_input, tty(true))
    ->  in_colors(Prompt, First, End), in_colors('|    ', Next, _)
    ;   First = '', Next = '', End = ""
    ),
    flush_output(user_output),
    prompt(Old, Next),
    prompt1(First),
    call_cleanup('$query_text'(user_input, Module, Text), after_text(Old, End)),
    '$text_query'(Text, Query0, [module(Module), variable_names(Names0)]),
    copy_term(Names0-Query0, Names-Query).

after_text(Prompt, End) :-
    prompt(_, Prompt),
    (   End == "" -> true ; write(user_output, End), flush_output(user_output)   ).

/* On a terminal with colors those of the class prompt are for the prompt, and
 * those of the class input for what is typed, up to the end of the line. End
 * ends them. */
in_colors(Prompt, Colored, End) :-
    (   current_prolog_flag(color_term, true),
        stream_property(user_input, tty(true)), stream_property(user_output, tty(true))
    ->  sequence(prompt, Start), sequence(input, Input),
        (   Start == "" -> Text = Prompt ; atomic_list_concat([Start, Prompt, "\e[0m"], Text)   ),
        (   Input == "" -> Colored = Text, End = ""
        ;   atomic_list_concat([Input, "\e[K", Text, Input], Colored), End = "\e[0m"
        )
    ;   Colored = Prompt, End = ""
    ).

sequence(Class, Sequence) :- catch(ansi_sgr(Class, Sequence), error(_, _), Sequence = "").

expanded(Query, Names, Query1, Names1) :-
    (   user:expand_query(Query, Query0, Names, Names0)
    ->  Query1 = Query0, Names1 = Names0
    ;   Query1 = Query, Names1 = Names
    ).

/* The text of the flag toplevel_prompt: ~m is the module if it is not user, ~d
 * says whether the debugger is on, ~l is the level and ~! the number of the
 * query in the history. */
prompt_text(Module, Prompt) :-
    current_prolog_flag(toplevel_prompt, Template),
    atom_codes(Template, Codes),
    phrase(prompt_codes(Codes, Module), Codes1),
    (   Codes1 = [0' |Rest] -> atom_codes(Prompt, Rest) ; atom_codes(Prompt, Codes1)   ).

prompt_codes([], _) --> [].
prompt_codes([0'~, Key|Codes], Module) -->
    { prompt_part(Key, Module, Text) }, !,
    { atom_codes(Text, Part) }, Part,
    prompt_codes(Codes, Module).
prompt_codes([Code|Codes], Module) --> [Code], prompt_codes(Codes, Module).

prompt_part(0'm, Module, Text) :- ( Module == user -> Text = '' ; atom_concat(Module, ': ', Text) ).
prompt_part(0'd, _, Text) :- ( current_prolog_flag(debug, true) -> Text = '[debug] ' ; Text = '' ).
prompt_part(0'l, _, Text) :-
    (   current_prolog_flag(break_level, Level), Level > 0 -> format(atom(Text), '[~d] ', [Level])
    ;   Text = ''
    ).
prompt_part(0'!, _, '').

/* Running a query. */
run(Query, Module, Names) :-
    no_answer,
    (   '$corrected_query'(Query, Module, Names, Goal)
    ->  expand_goal(Module:Goal, Goal1),
        print_message(silent, toplevel_goal(Goal1, Names)),
        (   answer(Goal1, Module, Names) -> true
        ;   print_message(query, query(no)), fail
        )
    ;   print_message(query, query(no)), fail
    ).

answer(Goal, Module, Names) :-
    '$condition_count'(Start),
    (   current_prolog_flag(toplevel_residue_vars, true)
    ->  call_cleanup(call_residue_vars(Goal, Residue), Exit = true)
    ;   Residue = [], call_cleanup(Goal, Exit = true)
    ),
    (   Exit == true -> Alternatives = false ; Alternatives = true   ),
    '$conditions'(Start, Module, Condition),
    answered(Alternatives, Module, Names, Residue, Condition), !.

/* It fails to get the next answer. */
answered(Alternatives, Module, Names, Residue, Condition) :-
    (   user:expand_answer(Names, Names0) -> true ; Names0 = Names   ),
    (   pairs(Names0) -> '$keep_answer'(Names0), Names1 = Names0 ; Names1 = Names   ),
    left(Module, Names1, Residue, Condition, Copy, Left),
    findall(Name, member(Name=_, Names), Used),
    current_prolog_flag(prompt_alternatives_on, When),
    (   When == determinism, Alternatives == false -> shown(yes, new, Copy, Used, Left)
    ;   When == groundness, \+ binds(Copy, Used, Left)
    ->  \+ \+ ( '$shown_answer'(Copy, Used, Left, _),
                next_answer([], Left),
                Left = Truth-Goals,
                print_message(query, query(yes(Truth, Goals))) )
    ;   choose(new, Alternatives, Copy, Used, Left)
    ).

pairs(Bindings) :- is_list(Bindings), maplist(pair, Bindings).
pair(Pair) :- nonvar(Pair), Pair = (Name=_), atomic(Name).

binds(Bindings, Used, Left) :- '$shown_answer'(Bindings, Used, Left, Shown), Shown \== [].

shown(How, New, Bindings, Used, Truth-Left) :-
    \+ \+ ( '$shown_answer'(Bindings, Used, Truth-Left, Shown),
            (   New == new -> next_answer(Shown, Truth-Left) ; true   ),
            Answer =.. [How, Shown, Truth, Left],
            print_message(query, query(Answer)) ).

/* The class of an answer that shows something is answer(odd) or answer(even) in
 * turn, so that a terminal can tell it from the one before. All that is said
 * until the next answer has the same class, otherwise the class query. */
no_answer :- nb_setval('$answer_class', query), nb_setval('$answer_parity', even).

next_answer(Shown, Left) :-
    (   Shown == [], Left == true-([]-[]) -> nb_setval('$answer_class', query)
    ;   nb_getval('$answer_parity', Last),
        (   Last == odd -> Parity = even ; Parity = odd   ),
        nb_setval('$answer_parity', Parity),
        nb_setval('$answer_class', answer(Parity))
    ).

/* Copy the proof condition together with the bindings and residual goals.
 * The prompt assigns their shared variables a single set of names. */
left(Module, Bindings, Residue, Condition, Copy, Truth-Left) :-
    findall(Rule, adds_residual_goals(Rule), Rules),
    foldl(added, Rules, Added, []),
    (   Condition == true
    ->  Truth = true, answer_parts(Module, Bindings, Residue, Added, Copy, Left)
    ;   answer_parts(Module, Bindings, Residue, [Condition|Added], Copy, [Truth|Goals]-Hidden),
        Left = Goals-Hidden
    ).

answer_parts(Module, Bindings, Residue, Added, Copy, Goals-Hidden) :-
    Shown = Bindings-Added,
    term_attvars(Bindings, Seen),
    exclude(one_of(Seen), Residue, Others),
    (   Seen == [], Residue == [], Added == []
    ->  Copy = Bindings, Added1 = Added, Left = [], Hidden0 = []
    ;   copy_term(Shown, Copy-Added1, Left),
        % Hidden goals have their own scope. Sharing a variable with
        % an added goal does not make the residue a query binding.
        (   Others == [] -> Hidden0 = [] ; copy_term(Others, _, Hidden0) )
    ),
    append(Added1, Left, Goals0),
    maplist('$unqualified_goal'(Module), Goals0, Goals),
    maplist('$unqualified_goal'(Module), Hidden0, Hidden).

one_of(Variables, X) :- member(Y, Variables), Y == X, !.

/* A rule that fails adds nothing. */
added(Rule, Goals0, Goals) :-
    (   phrase(Rule, Goals0, Goals1) -> Goals = Goals1 ; Goals = Goals0   ).

/* The keys that are answered while an answer is on the screen. */
choose(New, Alternatives, Bindings, Used, Left) :-
    shown(more, New, Bindings, Used, Left),
    key(Action),
    choice(Action, Alternatives, Bindings, Used, Left).

key(Action) :-
    get_single_char(Code),
    (   memberchk(Code, [-1, 4, 26]) -> Action = end
    ;   char_code(Char, Code), action(Chars, Action0), memberchk(Char, Chars) -> Action = Action0
    ;   print_message(query, no_action(Code)),
        print_message(query, query(action)), key(Action)
    ).

action([;, n, r, 'N', 'R', ' ', '\t'], redo).
action(['.', c, a, y, 'Y', '\n', '\r'], stop).
action([w], write).
action([p], print).
action([+], deeper).
action([-], flatter).
action([b], break).
action([h, ?], help).

choice(redo, _, _, _, _) :-
    print_message(query, if_tty([ansi(bold, '~w', [;])])), fail.
choice(stop, _, _, _, _) :-
    print_message(query, if_tty([ansi(bold, '~w', ['.'])])),
    no_answer,
    print_message(query, query(done)).
choice(end, _, _, _, _) :-
    print_message(query, if_tty([ansi(warning, '~w', ['EOF'])])),
    halt.
choice(help, Alternatives, Bindings, Used, Left) :-
    print_message(help, query(help)),
    print_message(query, query(action)),
    key(Action),
    choice(Action, Alternatives, Bindings, Used, Left).
choice(break, Alternatives, Bindings, Used, Left) :-
    break,
    choose(old, Alternatives, Bindings, Used, Left).
choice(Change, Alternatives, Bindings, Used, Left) :-
    current_prolog_flag(answer_write_options, Options0),
    changed(Change, Options0, Options, Text),
    set_prolog_flag(answer_write_options, Options),
    print_message(query, if_tty([ansi(comment, '~w', [Text])])),
    choose(old, Alternatives, Bindings, Used, Left).

changed(write, Options0, Options, '[write]') :- without_portray(Options0, Options).
changed(print, Options0, [portrayed(true)|Options], '[print]') :- without_portray(Options0, Options).
changed(deeper, Options0, Options, Text) :-
    (   selectchk(max_depth(Depth0), Options0, Options1)
    ->  Depth is Depth0*5, Options = [max_depth(Depth)|Options1],
        format(atom(Text), '[max_depth(~w)]', [Depth])
    ;   Options = Options0, Text = 'no max_depth'
    ).
changed(flatter, Options0, [max_depth(Depth)|Options], Text) :-
    (   selectchk(max_depth(Depth0), Options0, Options) -> Depth is max(1, Depth0//5)
    ;   Options = Options0, Depth = 10
    ),
    format(atom(Text), '[max_depth(~w)]', [Depth]).

without_portray(Options0, Options) :-
    exclude(==(portray(true)), Options0, Options1),
    exclude(==(portrayed(true)), Options1, Options).

/* residual_goals(:NonTerminal): a directive. After an answer the grammar rule
 * lists goals that are shown with those that are left. */
residual_goals(Rule) :-
    (   '$own_directive'(residual_goals(_))
    ->  Rule = _:Plain,
        must_be(callable, Plain),
        compile_aux_clauses([system_toplevel:adds_residual_goals(Rule)])
    ;   throw(error(context_error(nodirective, residual_goals(Rule)), _))
    ).
