:- module(system_output, ['$run_output'/2, write_size/4, with_output_to/3, format_predicate/2,
                          current_format_predicate/2, '$layout_output'/5]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).
:- autoload(library(apply)).
:- meta_predicate with_output_to(?, 0, +).

/* What is written for the user can be caught as well. With color(true) the
 * output passes for a terminal, so that messages are colored. */
with_output_to(Sink, Goal, Options) :-
    option(capture(Aliases), Options, []),
    must_be(list(oneof([user_output, user_error])), Aliases),
    (   option(color(true), Options) -> Color = true ; Color = false   ),
    (   Aliases == [], Color == false -> with_output_to(Sink, Goal)
    ;   with_output_to(Sink, caught(Aliases, Color, Goal))
    ).

caught(Aliases, Color, Goal) :-
    current_output(Out),
    (   Color == true -> set_stream(Out, tty(true)) ; true   ),
    findall(Stream-Alias, ( member(Alias, Aliases), stream_property(Stream, alias(Alias)) ), Old),
    setup_call_cleanup(forall(member(Alias, Aliases), set_stream(Out, alias(Alias))),
                       once(Goal),
                       forall(member(Stream-Alias, Old), set_stream(Stream, alias(Alias)))).

/* The directives of a format that programs define. */
:- dynamic writes/4.    % writes(Code, Module, Name, Arity)
:- meta_predicate format_predicate(+, 0), current_format_predicate(?, :).

format_predicate(Char, Spec) :-
    character(Char, Code),
    strip_module(Spec, M, Head),
    (   var(Head) -> throw(error(instantiation_error, context(system:format_predicate/2, _)))
    ;   compound(Head) -> compound_name_arity(Head, Name, Arity)
    ;   atom(Head) -> Arity = 0
    ;   Head == [] -> Arity = 0
    ;   throw(error(type_error(callable, Head), context(system:format_predicate/2, _)))
    ),
    (   Arity =:= 0
    ->  throw(error(domain_error(format_predicate, Head),
                    context(system:format_predicate/2, 'arity must be > 0')))
    ;   transaction(( retractall(writes(Code, _, _, _)),
                      assertz(writes(Code, M, Name, Arity)),
                      '$format_predicate'(Code) ))
    ).

character(Char, Code) :-
    (   var(Char) -> Error = instantiation_error
    ;   integer(Char), abs(Char) < 1<<63
    ->  (   between(0, 0x10ffff, Char) -> Code = Char ; Error = type_error(character_code, Char)   )
    ;   character_of(Char, Code0) -> Code = Code0
    ;   Error = type_error(character, Char)
    ),
    (   var(Error) -> true ; throw(error(Error, context(system:format_predicate/2, _)))   ).

character_of(Char, Code) :- catch(text_to_string(Char, Text), error(_, _), fail), string_codes(Text, [Code]).

current_format_predicate(Char, Spec) :-
    (   var(Char) -> Char = Code
    ;   integer(Char) -> Code = Char
    ;   character_of(Char, Code)
    ),
    strip_module(Spec, Context, Head),
    writes(Code, M, Name, Arity),
    compound_name_arity(Head0, Name, Arity),
    (   nonvar(Head), Head = Module:Head1, var(Module) -> Module-Head1 = M-Head0
    ;   M == Context -> Head = Head0
    ;   Head = M:Head0
    ).

% '$run_output'(Call, Column): Call writes and has to run goals for it, for ~@ and ~p in a format or to
% ask a hook such as portray/1. The text the goals write is put in their place. Then Call runs again.
:- meta_predicate '$run_output'(:, +).
'$run_output'(M:Call, Column) :- run(Call, M, Column).

run(format(Format), M, C) :- formatted(none, Format, [], M, C).
run(format(Format, Args), M, C) :- formatted(none, Format, Args, M, C).
run(format(Out, Format, Args), M, C) :- formatted(to(Out), Format, Args, M, C).
run(print(T), M, C) :- current_output(Out), run(print(Out, T), M, C).
run(print(Out, T), M, _) :- print_options(Os), shown(T, Os, M, S, Stop), put(Stop, Out, T, S, Os, _).
run(write(T), M, C) :- run(write_term(T, [numbervars(true)]), M, C).
run(write(Out, T), M, C) :- run(write_term(Out, T, [numbervars(true)]), M, C).
run(writeq(T), M, C) :- run(write_term(T, [quoted(true),numbervars(true)]), M, C).
run(writeq(Out, T), M, C) :- run(write_term(Out, T, [quoted(true),numbervars(true)]), M, C).
run(writeln(T), M, C) :- run(write_term(T, [numbervars(true),nl(true)]), M, C).
run(writeln(Out, T), M, C) :- run(write_term(Out, T, [numbervars(true),nl(true)]), M, C).
run(write_canonical(T), M, C) :- current_output(Out), run(write_canonical(Out, T), M, C).
run(write_canonical(Out, T), _, _) :-
    term_attvars(T, Vs), findall(_-none, member(_, Vs), List), pairs_keys(List, Vs),
    '$write_term'(Out, T, ['$canonical'(true),character_escapes_unicode(false),'$attributes'(List)], _).
run(write_term(T, Os), M, C) :- current_output(Out), run(write_term(Out, T, Os), M, C).
run(write_term(Out, T, Os0), M, _) :-
    ( select(truncated(B), Os0, Os) -> true ; Os = Os0 ),
    ( ( memberchk(portray(true), Os) ; memberchk(portray_goal(_), Os) ) -> shown(T, Os, M, S, Stop) ; S = T ),
    put(Stop, Out, T, S, Os, B).
print_options([portray(true),numbervars(true),quoted(true),character_escapes_unicode(true)]).

/* Materialize only the parts printed by hooks. A layout can measure and
 * write the result at several margins without asking the program again.
 * The ordinary writer owns the prefix emitted before an exception. */
'$layout_output'(Out, Term, Options, Shown, Write) :-
    (   ( memberchk(portray_goal(_), Options)
        ; memberchk(portray(true), Options),
          predicate_property(user:portray(_), number_of_clauses(N)), N > 0 )
    ->  shown(Term, Options, user, Shown, Stop),
        ( var(Stop) -> Write = ['$portrayed'(true)|Options]
        ; put(Stop, Out, Term, Shown, Options, _) )
    ;   Shown = Term, Write = Options
    ).

/* put(+Stop, +Out, +Term, +Shown, +Options, -Truncated). If a hook has thrown, the term is written up to
 * the place where that happened: the texts with two different marks there differ first at that place. */
put(Stop, Out, T, S, Os, B) :-
    var(Stop), !, attributed(T, Os, List), '$write_term'(Out, S, ['$portrayed'(true),'$attributes'(List)|Os], B).
put(stop(Mark, Text, Ball), Out, _, S, Os, _) :-
    marked(Mark, Text, "+", S, Os, One), marked(Mark, Text, "-", S, Os, Other),
    common(One, Other, Codes), format(Out, '~s', [Codes]), throw(Ball).
marked(Mark, Text, End, S, Os, Codes) :-
    with_output_to(codes(Codes),
                   \+ \+ ( string_concat(Text, End, Mark), current_output(Out), '$write_term'(Out, S, ['$portrayed'(true)|Os], _) )).
common([C|As], [C|Bs], Cs) :- !, Cs = [C|Cs1], common(As, Bs, Cs1).
common(_, _, []).

/* attributed(+Term, +Options, -List). The writer puts the attributes behind each variable of
 * List, between braces. The module of an attribute can write its value with attr_portray_hook/2. */
attributed(T, Os, List) :-
    (   memberchk(attributes(How), Os) -> true ; current_prolog_flag(write_attributes, How)   ),
    (   How == ignore -> List = [] ; term_attvars(T, Vs), described(Vs, How, List)   ).
described([], _, []).
described([V|Vs], How, [V-As|List]) :-
    (   How == dots -> As = dots
    ;   get_attrs(V, Attributes), pairs_of(Attributes, Pairs),
        (   How == write -> As = Pairs
        ;   portrayed(Pairs, V, Texts), atomic_list_concat(Texts, ', ', All), atom_string(All, Text),
            As = ['$portrayed'(Text)]
        )
    ),
    described(Vs, How, List).
pairs_of([], []).
pairs_of(att(M, Value, More), [M:Value|Pairs]) :- pairs_of(More, Pairs).
portrayed([], _, []).
portrayed([M:Value|Pairs], V, [Text|Texts]) :-
    (   with_output_to(string(Text), portray_attribute(M, Value, V)) -> true
    ;   format(string(Text), '~w = ...', [M])
    ),
    portrayed(Pairs, V, Texts).
portray_attribute(freeze, Goal, V) :- !, format('freeze(~w, ~w)', [V, Goal]).
portray_attribute(M, Value, V) :-
    current_predicate(attr_portray_hook, M:attr_portray_hook(_, _)), M:attr_portray_hook(Value, V).

% One goal at a time, so that all before it has been checked, and nothing after it.
formatted(Out, Format, Args0, M0, Column) :-
    unqualified(Args0, M0, Args1, M), ( is_list(Args1) -> Args = Args1 ; Args = [Args1] ),
    '$text'(Format, 10, text, Text), string_codes(Text, Codes),
    first_goal(Codes, Args, Before, Used, Kind, After, Rest0),
    (   goal(Kind, M, Rest0, Goal, Rest)
    ->  with_output_to(string(S), ( current_output(O), set_stream(O, line_position(Column)), outcome(Goal, R) ))
    ;   S = "", ( Out == none -> Arity = 2 ; Arity = 3 ),
        R = throw(error(format('not enough arguments'), context(system:format/Arity, _)))
    ),
    % A program can define ~a too. The text is not meant for its definition.
    ( writes(_, _, _, _) -> Written = '$portrayed'(S) ; Written = S ),
    ( R == true -> append(Before, [0'a|After], Codes1), append(Used, [Written|Rest], Args2), again(Out, Codes1, M:Args2)
    ; % The last ~, which nothing follows, ends the format as the goal has ended it.
      append(Before, `a~`, Codes1), append(Used, [Written], Args2), catch(again(Out, Codes1, Args2), _, true), R ).
goal(0'W, _, [T, Os|As], write_term(T, Os), As).
goal(0'p, _, [T|As], print(T), As).
goal(0'w, _, [T|As], write(T), As).
goal(0'q, _, [T|As], writeq(T), As).
goal(0'k, _, [T|As], write_canonical(T), As).
goal(0'@, M, [G|As], M:G, As).
goal(defined(C, N), _, As0, M:G, As) :-
    writes(C, M, Name, Arity), K is Arity-1,
    length(Own, K), append(Own, As, As0),
    compound_name_arguments(G, Name, [N|Own]).
unqualified(As, M, As, M) :- var(As), !.
unqualified(M:As0, _, As, N) :- !, unqualified(As0, M, As, N).
unqualified(As, M, As, M).
outcome(G, R) :- catch(proved(G, R), E, R = throw(E)).
proved(G, R) :- ( \+ call(G) -> R = fail ; R = true ).
again(none, Codes, Args) :- string_codes(F, Codes), format(F, Args).
again(to(Out), Codes, Args) :- string_codes(F, Codes), format(Out, F, Args).

first_goal([C|Cs], As, [C|Bs], Us, K, After, Rest) :-
    ( C = 0'~ -> directive(Cs, default, As, Bs, Us, K, After, Rest) ; first_goal(Cs, As, Bs, Us, K, After, Rest) ).
% The second argument is the number that stands before the directive.
directive([C|Cs], N, As, Bs, Us, K, After, Rest) :-
    ( C = 0'` -> Cs = [D|Cs1], Bs = [C,D|Bs1], directive(Cs1, D, As, Bs1, Us, K, After, Rest)
    ; C = 0'* -> As = [A|As1], Bs = [C|Bs1], Us = [A|Us1], directive(Cs, A, As1, Bs1, Us1, K, After, Rest)
    ; C = 0': -> Bs = [C|Bs1], directive(Cs, N, As, Bs1, Us, K, After, Rest)
    ; numeral([C|Cs], Ds, Cs1) ->
        number_codes(N1, Ds), append(Ds, Bs1, Bs), directive(Cs1, N1, As, Bs1, Us, K, After, Rest)
    ; C = 0'a, As = [A|As1], nonvar(A), A = '$portrayed'(_) ->
        Bs = [C|Bs1], Us = [A|Us1], first_goal(Cs, As1, Bs1, Us1, K, After, Rest)
    ; ( writes(C, _, _, _) -> K = defined(C, N) ; runs_goals(C, As), K = C ) -> Bs = [], Us = [], After = Cs, Rest = As
    ; Bs = [C|Bs1],
      ( memberchk(C, `~nNt|+`) -> first_goal(Cs, As, Bs1, Us, K, After, Rest)
      ; As = [A|As1], Us = [A|Us1], first_goal(Cs, As1, Bs1, Us1, K, After, Rest) ) ).
runs_goals(C, _) :- memberchk(C, `@pW`), !.
runs_goals(0'k, [T|_]) :- !, term_attvars(T, [_|_]).
runs_goals(C, _) :- memberchk(C, `wq`), \+ current_prolog_flag(write_attributes, ignore).
numeral([0'-|Cs], [0'-|Ds], Rest) :- !, digits(Cs, Ds, Rest), Ds = [_|_].
numeral(Cs, Ds, Rest) :- digits(Cs, Ds, Rest), Ds = [_|_].
digits([C|Cs], Ds, Rest) :- ( code_type(C, digit) -> Ds = [C|Ds1], digits(Cs, Ds1, Rest) ; Ds = [], Rest = [C|Cs] ).
digits([], [], []).

% shown(+Term, +Options, +Module, -Shown, -Stop): '$portrayed'(Text) stands for a subterm that the hook has
% written, '$portrayed'(Text, Subterm) for one that it declined after it had written Text. If the hook has
% thrown, it is not asked any more and Stop is stop(Mark, Text, Ball) with '$portrayed'(Mark) in that place.
shown(T, Os, M, S, Stop) :-
    ( cyclic_term(T) -> S = T
    ; ( member(portray_goal(G), Os) -> H = goal(M:G, Os, Stop) ; H = portray(Os, Stop) ),
      ( member(priority(P), Os) -> true ; P = 1200 ),
      show(T, P, H, S) ).
show(T, _, _, S) :- var(T), !, S = T.
show(T, _, H, S) :- stopped(H, Stop), nonvar(Stop), !, S = T.
show(T, P, H, S) :-
    with_output_to(string(Text), catch(( \+ ask(H, T, P) -> Done = false ; Done = true ), Ball, Done = threw(Ball))),
    ( Done = true -> S = '$portrayed'(Text)
    ; Done = threw(Ball) -> stopped(H, stop(Mark, Text, Ball)), S = '$portrayed'(Mark)
    ; inside(T, H, S1), ( Text == "", \+ functor(T, '$portrayed', _) -> S = S1 ; S = '$portrayed'(Text, S1) ) ).
stopped(portray(_, Stop), Stop).
stopped(goal(_, _, Stop), Stop).
ask(portray(_, _), T, _) :- user:portray(T).
ask(goal(G, Os, _), T, P) :- ( select(priority(_), Os, priority(P), Os1) -> true ; append(Os, [priority(P)], Os1) ), call(G, T, Os1).
inside(T, H, S) :-
    ( \+ compound(T) -> S = T
    ; T = [_|_] -> elements(T, H, S)
    ; arg(1, H, _), numbered(T, H) -> S = T
    ; T =.. [F|As], operand_priorities(As, F, H, Ps), operands(As, Ps, H, Bs), S =.. [F|Bs] ).
elements(L, H, S) :-
    ( var(L) -> S = L
    ; L = [A|As] -> S = [B|Bs], show(A, 999, H, B), elements(As, H, Bs)
    ; L == [] -> S = []
    ; show(L, 999, H, S) ).
numbered('$VAR'(N), H) :- integer(N), options(H, Os), memberchk(numbervars(true), Os).
options(portray(Os, _), Os).
options(goal(_, Os, _), Os).
operands([], _, _, []).
operands([A|As], [P|Ps], H, [B|Bs]) :- show(A, P, H, B), operands(As, Ps, H, Bs).
operand_priorities([_], {}, _, [1200]) :- !.
operand_priorities(As, F, H, Ps) :-
    atom(F), options(H, Os), \+ memberchk(ignore_ops(true), Os),
    ( memberchk(module(M), Os) -> true ; M = user ), operator(As, M:F, Ps), !.
operand_priorities(As, _, _, Ps) :- same_length(As, Ps), maplist(=(999), Ps).
operator([_], F, [P]) :- current_op(Q, T, F), ( memberchk(T, [fy,yf]) -> P = Q ; memberchk(T, [fx,xf]) -> P is Q-1 ).
operator([_,_], F, [P,R]) :-
    current_op(Q, T, F), ( T = xfx -> P is Q-1, R = P ; T = xfy -> P is Q-1, R = Q ; T = yfx -> P = Q, R is Q-1 ).

% The columns and lines that a term takes when it is written at the start of a line. Output that
% moves the cursor nowhere takes no line.
write_size(Term, Width, Height, Options0) :-
    '$options'(Options0, Options),
    limit(max_width, Options, Options1, Widest), limit(max_height, Options1, Options2, Highest),
    with_output_to(string(Text), write_term(Term, Options2)), string_codes(Text, Codes),
    extent(Codes, 0, 0, 1, Columns, Lines0),
    ( Columns =:= 0, Lines0 =:= 1 -> Lines = 0 ; Lines = Lines0 ),
    ( Widest == none -> true ; Columns =< Widest ), ( Highest == none -> true ; Lines =< Highest ),
    Width = Columns, Height = Lines.
limit(Name, Options, Rest, Limit) :-
    Option =.. [Name, Limit],
    ( select(Option, Options, Rest) -> must_be(integer, Limit) ; Rest = Options, Limit = none ).

% extent(Codes, Column, Widest so far, Line, Widest, Lines)
extent([], _, Widest, Line, Widest, Line).
extent([C|Cs], Column, Widest0, Line0, Widest, Lines) :-
    ( C =:= 10 -> Line is Line0+1, extent(Cs, 0, Widest0, Line, Widest, Lines)
    ; C =:= 27, Cs = [0'[|Cs1], append(_, [D|Cs2], Cs1), D >= 0'@, D =< 0'~ ->
        extent(Cs2, Column, Widest0, Line0, Widest, Lines)
    ; moved(C, Column, Next), Widest1 is max(Widest0, Next), extent(Cs, Next, Widest1, Line0, Widest, Lines) ).
moved(C, Column, Next) :-
    ( C =:= 9 -> Next is (Column//8+1)*8
    ; C =:= 13 -> Next = 0
    ; C =:= 8 -> Next is max(0, Column-1)
    ; code_type(C, width(Columns)) -> Next is Column+Columns
    ; Next = Column ).
