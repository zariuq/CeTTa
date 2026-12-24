:- module(system_output, ['$run_output'/2, write_size/4]).
:- autoload(library(error)).
:- autoload(library(lists)).

% '$run_output'(Call, Column): Call writes and has to run goals for it, for ~@ and ~p in a format or to
% ask a hook such as portray/1. The text the goals write is put in their place. Then Call runs again.
:- meta_predicate '$run_output'(:, +).
'$run_output'(M:Call, Column) :- run(Call, M, Column).

run(format(Format), M, C) :- formatted(none, Format, [], M, C).
run(format(Format, Args), M, C) :- formatted(none, Format, Args, M, C).
run(format(Out, Format, Args), M, C) :- formatted(to(Out), Format, Args, M, C).
run(print(T), M, _) :- print_options(Os), shown(T, Os, M, S), write_term(S, ['$portrayed'(true)|Os]).
run(print(Out, T), M, _) :- print_options(Os), shown(T, Os, M, S), write_term(Out, S, ['$portrayed'(true)|Os]).
run(write_term(T, Os), M, C) :- current_output(Out), run(write_term(Out, T, Os), M, C).
run(write_term(Out, T, Os0), M, _) :-
    ( select(truncated(B), Os0, Os) -> true ; Os = Os0 ),
    ( ( memberchk(portray(true), Os) ; memberchk(portray_goal(_), Os) ) -> shown(T, Os, M, S) ; S = T ),
    '$write_term'(Out, S, ['$portrayed'(true)|Os], B).
print_options([portray(true),numbervars(true),quoted(true),character_escapes_unicode(true)]).

% One goal at a time, so that all before it has been checked, and nothing after it.
formatted(Out, Format, Args0, M0, Column) :-
    unqualified(Args0, M0, Args1, M), ( is_list(Args1) -> Args = Args1 ; Args = [Args1] ),
    '$text'(Format, 10, text, Text), string_codes(Text, Codes),
    first_goal(Codes, Args, Before, Used, Kind, After, [G|Rest0]),
    ( Kind = 0'W -> Rest0 = [Os|Rest], Goal = write_term(G, Os)
    ; Rest = Rest0, ( Kind = 0'p -> Goal = print(G) ; Goal = M:G ) ),
    with_output_to(string(S), ( current_output(O), set_stream(O, line_position(Column)), outcome(Goal, R) )),
    ( R == true -> append(Before, [0'a|After], Codes1), append(Used, [S|Rest], Args2), again(Out, Codes1, Args2)
    ; % The lack of an argument for the last ~a ends the format as the goal has ended it.
      append(Before, `a~a`, Codes1), append(Used, [S], Args2), catch(again(Out, Codes1, Args2), _, true), R ).
unqualified(M:As0, _, As, N) :- !, unqualified(As0, M, As, N).
unqualified(As, M, As, M).
outcome(G, R) :- catch(( \+ G -> R = fail ; R = true ), E, R = throw(E)).
again(none, Codes, Args) :- string_codes(F, Codes), format(F, Args).
again(to(Out), Codes, Args) :- string_codes(F, Codes), format(Out, F, Args).

first_goal([C|Cs], As, [C|Bs], Us, K, After, Rest) :-
    ( C = 0'~ -> directive(Cs, As, Bs, Us, K, After, Rest) ; first_goal(Cs, As, Bs, Us, K, After, Rest) ).
directive([C|Cs], As, Bs, Us, K, After, Rest) :-
    ( ( C = 0'@ ; C = 0'p ; C = 0'W ) -> Bs = [], Us = [], K = C, After = Cs, Rest = As
    ; Bs = [C|Bs1],
      ( C = 0'` -> Cs = [D|Cs1], Bs1 = [D|Bs2], directive(Cs1, As, Bs2, Us, K, After, Rest)
      ; C = 0'* -> As = [A|As1], Us = [A|Us1], directive(Cs, As1, Bs1, Us1, K, After, Rest)
      ; memberchk(C, `0123456789-:`) -> directive(Cs, As, Bs1, Us, K, After, Rest)
      ; memberchk(C, `~nNt|+`) -> first_goal(Cs, As, Bs1, Us, K, After, Rest)
      ; As = [A|As1], Us = [A|Us1], first_goal(Cs, As1, Bs1, Us1, K, After, Rest) ) ).

% shown(+Term, +Options, +Module, -Shown): '$portrayed'(Text) stands for a subterm that the hook has
% written, '$portrayed'(Text, Subterm) for one that it declined after it had written Text.
shown(T, Os, M, S) :-
    ( cyclic_term(T) -> S = T
    ; ( member(portray_goal(G), Os) -> H = goal(M:G, Os) ; H = portray(Os) ),
      ( member(priority(P), Os) -> true ; P = 1200 ),
      show(T, P, H, S) ).
show(T, _, _, S) :- var(T), !, S = T.
show(T, P, H, S) :-
    with_output_to(string(Text), ( \+ ask(H, T, P) -> Done = false ; Done = true )),
    ( Done = true -> S = '$portrayed'(Text)
    ; inside(T, H, S1), ( Text == "", \+ functor(T, '$portrayed', _) -> S = S1 ; S = '$portrayed'(Text, S1) ) ).
ask(portray(_), T, _) :- user:portray(T).
ask(goal(G, Os), T, P) :- ( select(priority(_), Os, priority(P), Os1) -> true ; append(Os, [priority(P)], Os1) ), call(G, T, Os1).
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
options(portray(Os), Os).
options(goal(_, Os), Os).
operands([], _, _, []).
operands([A|As], [P|Ps], H, [B|Bs]) :- show(A, P, H, B), operands(As, Ps, H, Bs).
operand_priorities([_], {}, _, [1200]) :- !.
operand_priorities(As, F, H, Ps) :- atom(F), \+ ( options(H, Os), memberchk(ignore_ops(true), Os) ), operator(As, F, Ps), !.
operand_priorities(As, _, _, Ps) :- same_length(As, Ps), maplist(=(999), Ps).
operator([_], F, [P]) :- current_op(Q, T, F), ( memberchk(T, [fy,yf]) -> P = Q ; memberchk(T, [fx,xf]) -> P is Q-1 ).
operator([_,_], F, [P,R]) :-
    current_op(Q, T, F), ( T = xfx -> P is Q-1, R = P ; T = xfy -> P is Q-1, R = Q ; T = yfx -> P = Q, R is Q-1 ).

% The columns and lines that a term takes when it is written at the start of a line. Output that
% moves the cursor nowhere takes no line.
write_size(Term, Width, Height, Options) :-
    must_be(list, Options),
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
