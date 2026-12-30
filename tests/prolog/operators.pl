% Operators belong to modules, which inherit them as they do predicates.
:- use_module(laws).
:- use_module(library(filesex)).
:- discontiguous law/3.

:- dynamic([here/1, noted/2]).
:- tmp_file(operators, Dir), make_directory_path(Dir), assertz(here(Dir)).
file(Name, Lines) :-
    path(Name, File),
    setup_call_cleanup(open(File, write, Out), forall(member(L, Lines), ( write(Out, L), nl(Out) )), close(Out)).
path(Name, File) :- here(Dir), directory_file_path(Dir, Name, File).
% INTO loads the module file NAME.
get(Into, Name) :- path(Name, File), use_module(Into:File).
get(Into, Name, Imports) :- path(Name, File), use_module(Into:File, Imports).
seen(Module, Names, L) :- findall(op(P, T, N), ( member(N, Names), current_op(P, T, Module:N) ), L).
read_in(Module, Text, L) :- term_string(T, Text, [module(Module)]), T =.. L.
read_here(Text, L) :- term_to_atom(T, Text), T =.. L.

% A module has its own, and each kind of operator by itself.
law(( op(700, xfx, m1:(===>)), seen(m1, [===>], L), seen(user, [===>], L1) ), L-L1, [[op(700, xfx, ===>)]-[]]).
law(( current_op(P, T, m1:(===>)) ), P-T, [700-xfx]).
law(( m1:current_op(P, T, ===>) ), P-T, []).
law(( op(700, xfx, o1), seen(m1, [o1], L), seen(other, [o1], L1) ), L-L1, [[op(700, xfx, o1)]-[op(700, xfx, o1)]]).
law(( op(200, fy, m1:o1), seen(m1, [o1], L), length(L, N), seen(user, [o1], L1) ), N-L1, [2-[op(700, xfx, o1)]]).
law(( op(710, xfy, m1:o1), op(200, fy, m1:o1), current_op(P, T, m1:o1), T \== fy ), P-T, [710-xfy]).
law(( op(700, xfx, m1:[o2, o3]), seen(m1, [o2, o3], L) ), L, [[op(700, xfx, o2), op(700, xfx, o3)]]).
law(( op(700, xfx, m1:m2:o4), seen(m1, [o4], L), seen(m2, [o4], L1) ), L-L1, [[]-[op(700, xfx, o4)]]).
law(( op(700, xfx, unknown_yet:o5), current_module(unknown_yet) ), x, [x]).

% Without a module those of the program are meant, whoever calls.
law(( m1:op(700, xfx, o6), @(op(700, xfx, o7), m1), seen(user, [o6, o7], L) ), L, [[op(700, xfx, o6), op(700, xfx, o7)]]).

% One with priority 0 hides what a module would inherit.
law(( op(700, xfx, p1), op(0, xfx, m1:p1), seen(m1, [p1], L), seen(m2, [p1], L1) ), L-L1, [[]-[op(700, xfx, p1)]]).
law(( op(-1, xfx, m1:p1), seen(m1, [p1], L) ), L, [[op(700, xfx, p1)]]).
law(( op(0, xfx, p1), seen(m1, [p1], L), seen(user, [p1], L1) ), L-L1, [[]-[]]).
law(( op(700, xfx, m3:p2), add_import_module(m4, m3, start), seen(m4, [p2], L) ), L, [[op(700, xfx, p2)]]).
law(op(-1, xfx, p1), x, raises(domain_error(operator_priority, -1))).
law(op(-2, xfx, m1:p1), x, raises(domain_error(operator_priority, -2))).

% The module stands before all names, and it is not the system's.
law(op(700, xfx, [q1, user:q2]), x, raises(type_error(atom, user:q2))).
law(op(700, xfx, _:q1), x, raises(type_error(list, _:q1))).
law(op(700, xfx, system:q1), x, raises(permission_error(redefine, operator, system:q1))).
law(op(700, xfx, m1:','), x, raises(permission_error(modify, operator, ','))).
law(current_op(_, _, _:q1), x, raises(type_error(atom, _:q1))).

% Reading and writing with the operators of a module.
law(read_in(m1, "a ===> b", L), L, [[===>, a, b]]).
law(( open_string("a ===> b. ", S), read_term(S, T, [module(m1)]), T =.. L ), L, [[===>, a, b]]).
law(( read_term_from_atom('a ===> b', T, [module(m1)]), T =.. L ), L, [[===>, a, b]]).
law(read_in(m2, "a ===> b", _), x, raises(syntax_error(operator_expected))).
law(read_here('a ===> b', _), x, raises(syntax_error(operator_expected))).
law(m1:term_to_atom(_, 'a ===> b'), x, raises(syntax_error(operator_expected))).
law(with_output_to(string(S), write_term(===>(a, b), [module(m1)])), S, ["a===>b"]).
law(with_output_to(string(S), m1:writeq(===>(a, b))), S, ["===>(a,b)"]).
law(( op(0, xfx, m1:(=>)), with_output_to(string(S), write_term(=>(a, b), [module(m1)])) ), S, ["=>(a,b)"]).
law(with_output_to(string(S), write_term(=>(a, b), [module(never_seen)])), S, ["a=>b"]).
law(( module(m1), read_here('a ===> b', L), op(700, xfx, r1), module(user), seen(user, [r1], L1), seen(m1, [r1], L2) ), L-L1-L2,
    [[===>, a, b]-[]-[op(700, xfx, r1)]]).

% The text of a module declares them for that module. What it exports, others get too.
law(( file('a1.pl', [":- module(a1, [p/1, op(700, xfx, ~~>), op(200, xfy, &&), op(0, xfx, is), op(710, xfx, user:(#>>))]).",
                     ":- op(700, xfx, ===>).", "p(a ===> b).", "p(a ~~> b).",
                     ":- term_to_atom(T, 'a ===> b'), T =.. L, assertz(user:noted(read, L)).",
                     ":- with_output_to(string(S), writeq(===>(a, b))), assertz(user:noted(written, S)).",
                     ":- op(700, xfx, user:(====>)).",
                     ":- initialization(( findall(P, current_op(P, _, ===>), L), assertz(user:noted(later, L)) ))."]),
      get(b1, 'a1.pl'), seen(b1, [~~>, &&, is, ===>], L) ), L, [[op(700, xfx, ~~>), op(200, xfy, &&)]]).
law(( b1:p(X), X =.. L ), L, [[===>, a, b], [~~>, a, b]]).
law(noted(What, X), What-X, [read-[===>, a, b], written-"===>(a,b)", later-[]]).
law(seen(user, [~~>, &&, #>>, ====>], L), L, [[op(710, xfx, #>>), op(700, xfx, ====>)]]).
law(seen(user, [is], L), L, [[op(700, xfx, is)]]).
law(( get(b2, 'a1.pl', [p/1]), seen(b2, [~~>, &&], L) ), L, [[]]).
law(( get(b3, 'a1.pl', []), seen(b3, [~~>, &&], L) ), L, [[]]).
law(( get(b4, 'a1.pl', [op(_, _, ~~>)]), seen(b4, [~~>, &&], L) ), L, [[op(700, xfx, ~~>)]]).
law(( get(b5, 'a1.pl', except([p/1])), seen(b5, [~~>, &&], L) ), L, [[op(700, xfx, ~~>), op(200, xfy, &&)]]).
law(( get(b6, 'a1.pl', except([op(_, _, &&)])), seen(b6, [~~>, &&], L) ), L, [[op(700, xfx, ~~>)]]).
law(( path('a1.pl', F), format(string(S), ":- reexport(~q).", [F]), file('a2.pl', [":- module(a2, []).", S]),
      get(b7, 'a2.pl'), seen(a2, [~~>], L), seen(b7, [~~>], L1) ), L-L1, [[op(700, xfx, ~~>)]-[op(700, xfx, ~~>)]]).

% The next version of a text changes what it still names.
law(( file('a3.pl', [":- module(a3, [op(700, xfx, s1), op(700, xfx, s2)])."]), get(user, 'a3.pl'),
      file('a3.pl', [":- module(a3, [op(600, xfx, s1)])."]), path('a3.pl', F), load_files(F, []), seen(user, [s1, s2], L) ), L,
    [[op(600, xfx, s1), op(700, xfx, s2)]]).

% A text that is no module declares them for the one that loads it.
law(( file('a4.pl', [":- op(700, xfx, =~=>).", "f(a =~=> b)."]), path('a4.pl', F), consult(m5:F), seen(m5, [=~=>], L), seen(user, [=~=>], L1),
      m5:f(X), X =.. L2 ), L-L1-L2, [[op(700, xfx, =~=>)]-[]-[=~=>, a, b]]).

% A name that is an infix and a postfix operator follows its operand where no other
% begins, and before an operator that takes the whole.
:- op(200, xf, both1:both), op(700, xfx, both1:both), op(200, yf, both2:both), op(400, yfx, both2:both).
law(( seen(both1, [both], L), length(L, N) ), N, [2]).
law(read_in(both1, "a both b", L), L, [[both, a, b]]).
law(read_in(both1, "a both", L), L, [[both, a]]).
law(( read_in(both1, "[a both, b]", [_, X, _]), X =.. L ), L, [[both, a]]).
law(( read_in(both1, "f(a both)", [f, X]), X =.. L ), L, [[both, a]]).
law(read_in(both1, "a both (b)", L), L, [[both, a, b]]).
law(read_in(both1, "a both [b]", L), L, [[both, a, [b]]]).
law(read_in(both1, "a both - b", L), L, [[both, a, -b]]).
law(( read_in(both1, "a both -> b", [->, X, b]), X =.. L ), L, [[both, a]]).
law(( read_in(both1, "a = b both", [=, a, X]), X =.. L ), L, [[both, b]]).
law(read_in(both1, "a both both", L), L, [[both, a, both]]).
law(( read_in(both2, "a both both", [both, X]), X =.. L ), L, [[both, a]]).
law(( read_in(both2, "a + b both", [+, a, X]), X =.. L ), L, [[both, b]]).
law(( read_in(both2, "a both = b both", [=, X, Y]), X =.. L, Y =.. M ), L-M, [[both, a]-[both, b]]).
law(read_in(both1, "a both = b", _), x, raises(syntax_error(operator_expected))).
law(( X =.. [both, a], Y =.. [both, a, b], with_output_to(string(S), write_term([X, Y, -X], [module(both1)])) ), S, ["[a both,a both b,-a both]"]).

law(( here(Dir), delete_directory_and_contents(Dir), \+ exists_directory(Dir) ), x, [x]).

% What is missing in a call comes first, then the type of an operator, and then the priority.
law(op(a, _, a), x, raises(instantiation_error)).
law(op(1300, _, a), x, raises(instantiation_error)).
law(op(a, 2, a), x, raises(type_error(atom, 2))).
law(op(a, foo, a), x, raises(type_error(integer, a))).
law(op(1300, foo, a), x, raises(domain_error(operator_priority, 1300))).
law(op(200, foo, 1), x, raises(domain_error(operator_specifier, foo))).
law(op(200, xfx, 1), x, raises(type_error(list, 1))).

:- initialization(( check_laws(operators), halt )).
