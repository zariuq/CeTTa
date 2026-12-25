% Operators of a program. A library is read with the standard ones and with those
% that it declares itself, whatever the program has declared before it is loaded.
:- use_module(laws).
:- use_module(library(filesex)).
:- discontiguous law/3.

:- op(1150, fx, [record, goal, type, append, member, delete, public, class, rule, key]).
:- op(800, xfx, =>).
:- op(700, xfx, [-->, is_a, ::, <-]).
:- op(870, xfy, &).
:- op(100, fx, @).
:- op(300, yfx, /).
:- op(200, fy, [-, ~]).
:- op(1000, xfy, or).
:- use_module(library(dcg/basics)).

% Each law calls a library that is not loaded before.
law(( recordz(k, v), recorded(k, X), current_key(K), K == k ), X-K, [v-k]).
law(ord_union([a, c], [b], S), S, [[a, b, c]]).
law(ord_union([[a], [b, c], [a, d]], S), S, [[a, b, c, d]]).
:- dynamic([tree/2]).
tree(X, Y) :- ( X = Y -> true ; \+ X == Y ), findall(Z, member(Z, [a|Y]), _).
law(( with_output_to(string(S), listing(tree/2)), split_string(S, "\n", " ", L), nth1(3, L, H) ), H, ["tree(X, Y) :-"]).
law(( format_time(string(S), '%Y-%m-%d', 0), parse_time(S, T) ), S-T, ["1970-01-01"-0.0]).
law(( list_to_assoc([a-1, b-2], T), put_assoc(c, T, 3, T1), assoc_to_list(T1, L) ), L, [[a-1, b-2, c-3]]).
law(( vertices_edges_to_ugraph([a], [b-c], G), top_sort(G, L), msort(L, M) ), M, [[a, b, c]]).
law(( option(x(X), [y(1), x(2)]), merge_options([a(1)], [a(2), b(3)], M) ), X-M, [2-[a(1), b(3)]]).
law(aggregate_all(count-max(X), member(X, [1, 3, 2]), R), R, [3-3]).
law(foldl([X, A, B]>>(B is A+X), [1, 2, 3], 0, S), S, [6]).
law(( phrase(xinteger(X), `ff`), phrase(number(Y), `-1.5`) ), X/Y, [255/(-1.5)]).
law(must_be(positive_integer, a), x, raises(type_error(positive_integer, a))).
law(term_subsumer(f(a, b), f(c, b), G), G, [f(_, b)]).
law(( read_term_from_atom('a & b & c', T, []), T = (X & _) ), X, [a]).

% What a module declares for itself is not seen by others, what it exports is.
:- dynamic(here/1).
module_file(Name, Clauses) :-
    here(Dir), directory_file_path(Dir, Name, File),
    setup_call_cleanup(open(File, write, Out), forall(member(C, Clauses), ( write(Out, C), nl(Out) )), close(Out)),
    use_module(File).
:- tmp_file(operators, Dir), make_directory_path(Dir), assertz(here(Dir)).
readable(Text) :- catch(term_to_atom(_, Text), error(syntax_error(_), _), fail).
law(( module_file('inner.pl', [":- module(inner, [inner/1]).", ":- op(700, xfx, ===>).", ":- op(1200, xfx, =>).", "inner(a ===> b)."]), inner(X), X =.. L ), L, [[===>, a, b]]).
law(( member(T, ['a ===> b', 'a => b, c']), ( readable(T) -> R = yes ; R = no ) ), R, [no, yes]).
law(( current_op(P, xfx, =>) ), P, [800]).
law(( module_file('outer.pl', [":- module(outer, [outer/1, op(700, xfx, ~~>)]).", "outer(a ~~> b)."]), outer(X), X =.. L ), L, [[~~>, a, b]]).
law(( readable('a ~~> b') -> R = yes ; R = no ), R, [yes]).
law(( here(Dir), delete_directory_and_contents(Dir), \+ exists_directory(Dir) ), x, [x]).

:- initialization(( check_laws(program_operators), halt )).
