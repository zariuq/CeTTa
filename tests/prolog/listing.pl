% Clauses as portray_clause/1,2,3 lays them out, and predicates as listing/1,2
% shows them. A text is given by its lines, each of which ends in a newline.
:- use_module(laws).
:- use_module(library(listing)).
:- use_module(library(lists)).
:- use_module(library(readutil)).
:- discontiguous law/3, text/1.
:- op(1100, xfx, or_if).
:- op(700, xfx, ~~>).

lines(Goal, Lines) :-
    with_output_to(string(Text), Goal),
    split_string(Text, "\n", "", Parts), append(Lines, [""], Parts), !.
clause_lines(Clause, Lines) :- lines(portray_clause(Clause), Lines).
clause_lines(Clause, Options, Lines) :- lines(portray_clause(current_output, Clause, Options), Lines).

% Each text is read and printed again with the names that it has, and does not
% change.
again(Lines, Printed) :-
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open_string(Text, In), read_term(In, Clause, [variable_names(Names)]), close(In)),
    clause_lines(Clause, [variable_names(Names)], Printed).
law(again(Lines, Printed), Printed, [Lines]) :- text(Lines).

% facts, heads and what stands between a head and a body
text(["foo."]).
text(["foo(X, _, 'A b', \"c \\\"d\\\"\", 'e\\nf', [1, 2|X], {y, z}, -1, - 1, 1-2, m:n, a*(b+c), bar())."]).
text(["foo((a:-b, c), (a, b), [(a:-b), (c, d)], dynamic, - -a, \\+a, f(+), + (-), b=(+))."]).
text(["m:foo(X) :-", "    bar(X)."]).
text(["X :-", "    foo(X)."]).
text(["foo(X), [a] -->", "    \"abc\",", "    [X],", "    { bar(X)", "    },", "    !."]).
text(["foo -->", "    []."]).
text(["foo(X) =>", "    bar(X)."]).
text(["foo(X), X>1 =>", "    true."]).
text([":- foo,", "   bar."]).
text([":- (   a", "   ->  b", "   ;   c", "   )."]).
text([":- (dynamic foo/1, bar/2)."]).
text([":- initialization(main, main)."]).
text(["?- foo(X),", "   bar(X)."]).
text([":- module(shop,", "          [ buy/2,", "            op(700, xfx, ~~>)", "          ])."]).
text([":- module(shop,", "          [])."]).
law(clause_lines((a:-true), L), L, [["a."]]).
law(clause_lines((a:-true, b), L), L, [["a :-", "    true,", "    b."]]).
law(clause_lines((a, b), L), L, [["a,", "b."]]).

% conjunctions, alternatives, conditions and negation
text(["foo(X) :-",
      "    bar(X),",
      "    !,",
      "    (   X=1",
      "    ->  true,",
      "        nl",
      "    ;   X=2",
      "    ->  fail",
      "    ;   bar",
      "    ),",
      "    baz."]).
text(["foo :-",
      "    (   a",
      "    ;   b,",
      "        c",
      "    ;   (   d",
      "        ;   e",
      "        ),",
      "        f",
      "    )."]).
text(["foo :-",
      "    (   (   a",
      "        ;   b",
      "        )",
      "    ;   c",
      "    )."]).
text(["foo :-",
      "    (   a",
      "    *-> b",
      "    ;   c",
      "    ),",
      "    (   d",
      "    ->  e",
      "    )."]).
text(["foo :-",
      "    (   (   a",
      "        ->  b",
      "        ;   c",
      "        )",
      "    ->  (   d",
      "        ->  e",
      "        ;   f",
      "        )",
      "    ;   g",
      "    )."]).
text(["foo :-",
      "    \\+ a,",
      "    \\+ ( b,",
      "         c",
      "       ),",
      "    \\+ (   d",
      "       ->  e",
      "       ;   f",
      "       ),",
      "    \\+ \\+ ( g,",
      "            h",
      "          )."]).
text(["foo :-",
      "    { a,",
      "      b",
      "    },",
      "    { (   c",
      "      ;   d",
      "      )",
      "    }."]).
law(clause_lines((foo:-(a, b), c, d), L), L, [["foo :-", "    a,", "    b,", "    c,", "    d."]]).
law(clause_lines((foo:-((a, b), c), d), L), L,
    [["foo :-", "    ( a,", "      b", "    ),", "    c,", "    d."]]).

% A goal with an operator above that of its place has parentheses on lines of
% their own.
text(["foo :-", "    a or_if b."]).
text(["foo :-",
      "    ( a or_if b",
      "    ),",
      "    \\+ ( a or_if b",
      "       ),",
      "    a~~>b,",
      "    bar((a or_if b), [(a:-b)]),",
      "    (   ( a or_if b",
      "        )",
      "    ;   a or_if b",
      "    )."]).
text(["foo :-", "    (dynamic a/1)."]).

% The highest priority that the operator of a goal can have in each place
% without such parentheses.
limit(Clause, Limit) :-
    op(700, xfx, grade), clause_lines(Clause, Lines),
    aggregate_all(max(P), ( member(P, [900, 901, 999, 1000, 1001, 1049, 1050, 1051, 1099, 1100, 1101, 1199, 1200]),
                            op(P, xfx, grade), clause_lines(Clause, Lines) ), Limit).
law(limit((foo:-grade(a, b)), P), P, [1199]).
law(limit((foo:-grade(a, b), c), P), P, [999]).
law(limit((foo:-c, grade(a, b)), P), P, [1000]).
law(limit((foo:-(grade(a, b);c)), P), P, [1099]).
law(limit((foo:-(c;grade(a, b))), P), P, [1100]).
law(limit((foo:-(grade(a, b)->c;d)), P), P, [1049]).
law(limit((foo:-(c->grade(a, b);d)), P), P, [1050]).
law(limit((foo:-(c->grade(a, b))), P), P, [1050]).
law(limit((foo:- \+grade(a, b)), P), P, [900]).
law(limit((foo:-{grade(a, b)}), P), P, [1000]).
law(limit((foo-->grade(a, b)), P), P, [1199]).
law(limit((:-grade(a, b)), P), P, [1199]).
law(limit(grade(a, b), P), P, [1200]).

% A control structure in the place of a goal argument has every argument on
% a line of its own. What counts is the declaration of the predicate.
:- meta_predicate twice(0, ?), shop:visit(0).
twice(_, _).
shop:visit(_).
text(["foo(L) :-",
      "    findall(X,",
      "            ( bar(X),",
      "              baz",
      "            ),",
      "            L),",
      "    findall(X, bar(X), L)."]).
text(["foo :-",
      "    catch((   a",
      "          ->  b",
      "          ;   forall(c,",
      "                     (   d",
      "                     ;   e",
      "                     ))",
      "          ),",
      "          _,",
      "          true)."]).
text(["foo :-",
      "    twice(( a,",
      "            b",
      "          ),",
      "          (c, d)),",
      "    thrice((a, b), (c, d)),",
      "    twice(a, (c, d))."]).
text(["foo :-", "    visit((a, b))."]).
law(clause_lines((foo:-visit((a, b))), [module(shop)], L), L,
    [["foo :-", "    visit(( a,", "            b", "          ))."]]).

% a control structure in another module
text(["foo :-", "    m:", "    (   a,", "        b", "    )."]).
text(["foo :-", "    m:a,", "    :(m,", "      ( b,", "        c", "      ))."]).

% What does not fit on the line has lines of its own, but not a term with an
% operator, a head or a fact.
text(["foo(X) :-",
      "    bar([ aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,",
      "          bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
      "        | X",
      "        ],",
      "        baz(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, b, c),",
      "        'b z'(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,",
      "              bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb),",
      "        c+aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa+bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb,",
      "        { c",
      "        },",
      "        _{ a:X,",
      "           b:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
      "         },",
      "        c)."]).
text(["foo(X) :-",
      "    X=bar(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb)."]).
text(["foo(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, c) :-",
      "    d."]).
text(["foo(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, c)."]).

% The most letters that an atom can have while its goal stays on one line. The
% text is measured as write/1 has it: without quotes, without blanks after
% commas, with '$VAR'(N) for a variable, and two columns for a wide character.
most(Atom, Goal, N) :-
    aggregate_all(max(I), ( between(1, 90, I), length(Codes, I), maplist(=(0'a), Codes), atom_codes(Atom, Codes),
                            clause_lines((foo:-Goal), [_, _]) ), N).
law(most(A, bar(A, b), N), N, [67]).
law(most(A, bar(A, 'B c'), N), N, [65]).
law(most(A, bar(A, "b c"), N), N, [65]).
law(most(A, bar(A, _), N), N, [61]).
law(most(A, bar(A, [b, c, d]), N), N, [61]).
law(most(A, bar(A, b+c*2), N), N, [63]).
law(most(A, bar(A, '日本'), N), N, [64]).
% nineteen columns are never too many
law(clause_lines((a:-bar(bbbb, cccc, dddd), bar(bbbb, cccc, ddddd)), [indent(60)], L), L, [Shifted]) :-
    format(string(Blanks), "~t~60|", []),
    maplist(string_concat(Blanks),
            ["a :-", "    bar(bbbb, cccc, dddd),", "    bar(bbbb,", "        cccc,", "        ddddd)."], Shifted).

% Variables have the names A, B, ... in the order of the text, and _ if they
% occur once. Printing binds none of them.
law(clause_lines(foo(X, Y, X, _, Y), L), L, [["foo(A, B, A, _, B)."]]).
law((length(Vs, 28), clause_lines(foo(Vs, Vs), L)), L, [[S]]) :-
    numlist(0, 27, Ns), findall('$VAR'(N), member(N, Ns), Names),
    format(string(S), "~W.", [foo(Names, Names), [numbervars(true), spacing(next_argument)]]).
law(clause_lines(foo('$VAR'(1), '$VAR'('Foo'), '$VAR'(foo), '$VAR'(-1)), L), L, [["foo(B, Foo, '$VAR'(foo), S_1)."]]).
law(clause_lines(foo(X, Y, Y, Z, Z, _), [variable_names(['B'=X, 'More'=1])], L), L, [["foo(B, A, A, C, C, _)."]]).
law((T = foo(X, _, X), clause_lines(T, _)), T, [foo(V, _, V)]).
law((T = foo(X, _, X), catch(portray_clause(current_output, T, [quoted(maybe)]), _, true)), T, [foo(V, _, V)]).
law((put_attr(X, colour, red), clause_lines(foo(X, X), L), get_attr(X, colour, C)), L-C, [["foo(A, A)."]-red]).

% the options of portray_clause/3
:- multifile user:portray/1.
:- dynamic user:portray/1.
user:portray(secret) :- write(hidden).
law(clause_lines((a:-b, (c;d)), [indent(3)], L), L,
    [["   a :-", "       b,", "       (   c", "       ;   d", "       )."]]).
law(clause_lines(foo('A', "b"), [quoted(false)], L), L, [["foo(A, b)."]]).
law(clause_lines(foo(secret), [portray(true)], L), L, [["foo(secret)."]]).
law(clause_lines(a, [no_such_option(1)], L), L, [["a."]]).
law(portray_clause(current_output, a, foo), x, raises(type_error(list, foo))).
law(portray_clause(current_output, a, [indent(2)|foo]), x, raises(type_error(list, [indent(2)|foo]))).
law(portray_clause(current_output, a, _), x, raises(instantiation_error)).
law(portray_clause(current_output, a, [1]), x, raises(type_error(option, 1))).
law(portray_clause(current_output, a, [indent(_)]), x, raises(instantiation_error)).
law(portray_clause(current_output, a, [quoted(maybe)]), x, raises(type_error(bool, maybe))).
law(portray_clause(current_output, foo(X), [variable_names([x=X])]), x, raises(domain_error(variable_name, x))).

% the stream of portray_clause/2,3, and a clause that does not begin its line
to_file(Out, Goal, Text) :-
    tmp_file(listing, File), open(File, write, Out), call_cleanup(Goal, close(Out)),
    read_file_to_string(File, Text, []), delete_file(File).
law((lines(to_file(Out, portray_clause(Out, (a:-b)), T), L)), L-T, [[]-"a :-\n    b.\n"]).
law(lines(( write('% '), portray_clause((a:-b)) ), L), L, [["% a :-", "    b."]]).
law(portray_clause(_, a), x, raises(instantiation_error)).
law(portray_clause(user_input, a), x, raises(permission_error(write, stream, user_input))).
law(portray_clause(no_such_stream, a), x, raises(type_error(stream, no_such_stream))).

% A term that contains itself is written with an equation for it, and a clause
% whose layout would have no end is printed too.
law((X = f(X), clause_lines((a:-b(X), \+ c(X)), L)), L,
    [["a :-", "    @(b(S_1), [S_1=f(S_1)]),", "    \\+ @(c(S_1), [S_1=f(S_1)])."]]).
law((X = (b, X), clause_lines((a:-X), L)), L, [["a :-", "    b,", "    @(S_1, [S_1=(b, S_1)])."]]).

% The predicates that are listed. Their variables have the names that they
% have here.
:- dynamic stock/2, made/1, nothing/0.
:- discontiguous stock/2.
stock(Item, N) :- order(Item, _Where), ( N > 10 -> true ; N = 0 ).
stock(apple, 3).
order(_, _Any).
rhyme(X, A) --> word(X), word(A).
:- multifile hook/1.
:- public open_day/1.
open_day(monday).
:- module_transparent here/0.
here.
:- thread_local mine/1.
:- volatile stock/2.
:- table path/2.
path(X, Y) :- edge(X, Y).
edge(a, b).
stock(pear, _).

law(lines(listing(order/2), L), L, [["order(_, _Any).", ""]]).
law(lines(listing(stock), L), L,
    [[":- dynamic stock/2.",
      ":- volatile stock/2.",
      "",
      "stock(Item, N) :-",
      "    order(Item, _Where),",
      "    (   N>10",
      "    ->  true",
      "    ;   N=0",
      "    ).",
      "stock(apple, 3).",
      "stock(pear, _).",
      ""]]).
law(lines(listing(stock(pear, 7), [variable_names(generated)]), L), L,
    [[":- dynamic stock/2.",
      ":- volatile stock/2.",
      "",
      "stock(A, B) :-",
      "    order(A, _),",
      "    (   B>10",
      "    ->  true",
      "    ;   B=0",
      "    ).",
      "stock(pear, _).",
      ""]]).
law(lines(listing(order/2, [indent(2)]), L), L, [["  order(_, _Any).", ""]]).
law(lines(listing(nothing/0), L), L, [[":- dynamic nothing/0.", "", ""]]).
law(lines(listing([path/2, rhyme//2]), L), L,
    [[":- table path/2 as variant.",
      "",
      "path(X, Y) :-",
      "    edge(X, Y).",
      "",
      "rhyme(X, A, B, C) :-",
      "    word(X, B, D),",
      "    word(A, D, C).",
      ""]]).
law(lines(listing(open_day/1), L), L, [[":- public open_day/1.", "", "open_day(monday).", ""]]).
law(lines(listing(here/0), L), L, [[":- module_transparent here/0.", "", "here.", ""]]).
law(lines(listing(mine/1), L), L,
    [[":- thread_local mine/1.",
      ":- dynamic mine/1.",
      ":- volatile mine/1.",
      "",
      "%   No thread has clauses for mine/1",
      ""]]).
law(lines(listing(twice(_, _)), L), L, [[":- meta_predicate twice(0,?).", "", "twice(_, _).", ""]]).
law(lines(listing(system:atom_length/2), [L|_]), L, ["%   Foreign: atom_length/2"]).

% a clause that the program makes
law((assertz((made(X) :- order(X, Y), order(Y, _))), lines(listing(made(_)), L), retractall(made(_))), L,
    [[":- dynamic made/1.", "", "made(A) :-", "    order(A, B),", "    order(B, _).", ""]]).

% A predicate of another module has its module, unless the request names it.
:- dynamic shop:hook/1, kiosk:'$hidden'/0.
shop:hook(1).
shop:wide(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb).
kiosk:order(1).
kiosk:order(2).
kiosk:'$hidden'.
law(lines(listing([shop:hook/1, order/2]), L), L,
    [[":- dynamic shop:hook/1.", "", "shop:hook(1).", "", "order(_, _Any).", ""]]).
law(lines(listing(shop:hook/1), L), L, [[":- dynamic hook/1.", "", "hook(1).", ""]]).
law(lines(listing(shop:[hook]), L), L, [[":- dynamic hook/1.", "", "hook(1).", ""]]).
law(lines(listing(hook), L), L,
    [[":- dynamic shop:hook/1.", "", "shop:hook(1).", "", ":- multifile hook/1.", "", ""]]).
law(lines(listing(order), L), L, [["kiosk:order(1).", "kiosk:order(2).", "", "order(_, _Any).", ""]]).
law(lines(listing([shop:wide/2]), L), L,
    [["shop:wide(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,",
      "          bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb).",
      ""]]).

% a whole module, and one that there is not
law(lines(listing(kiosk:_), L), L, [["", "order(1).", "order(2)."]]).
law(lines(listing(no_such_module:_), L), L, [[]]).

% a clause by its reference
law((clause(stock(apple, _), true, R), lines(listing(R), L)), L, [["stock(apple, 3)."]]).
law((assertz(made(1), R), erase(R), listing(R)), x, []).

% the text as it stands in the file
header(Ref, Header) :-
    clause_property(Ref, file(File)), clause_property(Ref, line_count(Line)),
    format(string(Header), "% From ~w:~w", [File, Line]).
law(lines(listing(stock/2, [source(true)]), L), L,
    [[":- dynamic stock/2.",
      ":- volatile stock/2.",
      "",
      First,
      "stock(Item, N) :- order(Item, _Where), ( N > 10 -> true ; N = 0 ).",
      "stock(apple, 3).",
      Last,
      "stock(pear, _).",
      ""]]) :-
    findall(Header, ( clause(stock(_, _), _, R), header(R, Header) ), [First, _, Last]).

% a file that is there no more
write_clauses(File, Name, N) :-
    tmp_file(listing, File),
    setup_call_cleanup(open(File, write, Out),
                       forall(between(1, N, I), format(Out, "~w(~d, Key, Value) :- seen(Key), other(Value, Key).~n", [Name, I])),
                       close(Out)).
law((write_clauses(File, gone, 1), load_files(File, []), delete_file(File), lines(listing(gone/3), L)), L,
    [["gone(1, A, B) :-", "    seen(A),", "    other(B, A).", ""]]).

% requests that name no predicate
law(listing(no_such), x, raises(existence_error(procedure, no_such))).
law(listing(no_such/1), x, raises(existence_error(procedure, no_such/1))).
law(listing(shop:order/2), x, raises(existence_error(procedure, shop:order/2))).
law(listing(3), x, raises(type_error(predicate_indicator, 3))).
law(listing("order"), x, raises(type_error(predicate_indicator, "order"))).
law(listing(order/(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law(lines(listing([]), L), L, [[]]).
law(lines(catch(listing([open_day/1, no_such/1, stock/2]), error(E, _), true), L), E-L,
    [existence_error(procedure, no_such/1)-[":- public open_day/1.", "", "open_day(monday).", ""]]).

% no goal leaves a choice
leaves(Goal, What) :-
    with_output_to(string(_), ( call_cleanup(Goal, Done = true), ( Done == true -> What = nothing ; What = choice ) )).
law(leaves(portray_clause((a:-b, (c;d->e), \+ f, findall(_, (g, h), _))), W), W, [nothing]).
law(leaves(listing([stock, order/2, made(_)]), W), W, [nothing]).
law(leaves(listing(stock(_, _), [source(true)]), W), W, [nothing]).

% The time grows with the length of the text: 32 times the parts take less
% than 32^1.5 times the time, halfway between linear and quadratic. The faster
% of two runs counts. Other work on the machine can slow a run down, so only
% what is too slow three times counts.
grows(Kind) :-
    between(1, 3, _), seconds(Kind, 125, A), seconds(Kind, 4000, B), B < 32 ** 1.5 * max(A, 0.001), !.
% clauses of a file, whose variables are looked up there, or one big clause
seconds(clauses, N, S) :- !,
    atom_concat(row, N, Name), write_clauses(File, Name, N), load_files(File, []),
    call_cleanup(fastest(listing(Name/3), S), delete_file(File)).
seconds(Kind, N, S) :-
    numlist(1, N, Ns), foldl(part(Kind), Ns, a, Term), whole(Kind, Term, Goal),
    fastest(portray_clause((foo:-Goal)), S).
fastest(Goal, S) :- run(Goal, A), run(Goal, B), S is min(A, B).
run(Goal, S) :-
    statistics(cputime, A), with_output_to(string(_), Goal), statistics(cputime, B), S is B-A.
part(elements, _, T, [b|T]).
part(variables, _, T, [_|T]).
part(goals, _, T, (b, T)).
part(first_goals, _, T, (T, b)).
part(conditions, _, T, (b -> c ; T)).
part(negations, _, T, \+ T).
part(arguments, _, T, bar(T, b)).
part(sums, _, T, T+b).
whole(Kind, T, Goal) :-
    ( memberchk(Kind, [elements, variables]) -> Goal = bar(T, T) ; Kind == sums -> Goal = (_ = T) ; Goal = T ).
law(grows(Kind), x, [x]) :-
    member(Kind, [elements, variables, goals, first_goals, conditions, negations, arguments, sums, clauses]).

:- initialization(( check_laws(listing), halt )).
