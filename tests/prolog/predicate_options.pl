% The options that predicates declare: asking for them, checking values and
% programs, and finding declarations in clauses.
:- use_module(laws).
:- use_module(library(predicate_options)).
:- use_module(library(option)).
:- use_module(library(lists)).
:- discontiguous law/3.

:- predicate_options(foo/2, 2, [a(integer), b(-integer), c(+oneof([x,y])), d(callable), e(any), a(atom), f,
                                g(1,2)]).
:- predicate_options(two/3, 1, [x(integer), z(atom)]).
:- predicate_options(two/3, 2, [y(integer)]).
:- predicate_options(gram//2, 1, [t(integer)]).
:- predicate_options(own/2, 2, [o(atom), pass_to(foo/2, 2)]).
:- predicate_options(files/2, 2, [o(atom), pass_to(system:close/2, 2)]).
:- predicate_options(unqualified/2, 2, [o(atom), pass_to(close/2, 2)]).
:- predicate_options(circle/2, 2, [o(atom), pass_to(circle/2, 2)]).
:- predicate_options(ring1/2, 2, [o1(atom), pass_to(ring2/2, 2)]).
:- predicate_options(ring2/2, 2, [o2(atom), pass_to(ring1/2, 2)]).
:- predicate_options(typed/1, 1, [l(list(integer)), i(integer;list(atom)), n(nonneg), g(ground), k(callable+2),
                                  u(nosuch), p(list), m(+integer,-atom), w(between(1,3))]).
:- predicate_options(bare/1, 1, []).
:- predicate_options(elsewhere:there/1, 1, [z(integer)]).

foo(_, _).
two(_, _, _).
gram(_, _) --> [].
own(_, _).
files(_, _).
unqualified(_, _).
circle(_, _).
ring1(_, _).
ring2(_, _).
typed(_).
bare(_).
elsewhere:there(_).
undeclared(_).

/* An option and the conditions on its variables. */
conditions(Goal, Term, Term1-Conditions) :- call(Goal), copy_term(Term, Term1, Conditions).

% ----- which arguments -----
law(current_option_arg(foo/2, A), A, [2]).
law(current_option_arg(two/3, A), A, [1,2]).
law(current_option_arg(two/N, A), N-A, [3-1,3-2]).
law(current_option_arg(gram/4, A), A, [1]).
law(current_option_arg(bare/1, A), A, [1]).
law(current_option_arg(undeclared/1, A), A, []).
law(current_option_arg(nosuch/2, A), A, []).
law(current_option_arg(nosuch, A), A, []).
law(current_option_arg(3, A), A, []).
law(current_option_arg(open/4, A), A, [4]).
law(current_option_arg(elsewhere:open/4, A), A, [4]).
law(current_option_arg(elsewhere:P, A), P-A, [there/1-1]).
law(current_option_arg(M:there/1, A), M-A, [elsewhere-1]).
law(current_option_arg(there/1, A), A, []).
law((current_option_arg(M:open/4, A), M == system), M-A, [system-4]).

% ----- which options -----
law(conditions(current_predicate_option(foo/2, 2, a(X)), X, C), C,
    [X1-[predicate_option_type(integer,X1)], X2-[predicate_option_type(atom,X2)]]).
law(current_predicate_option(foo/2, 2, a(1)), x, [x]).
law(current_predicate_option(foo/2, 2, a(x)), x, []).
law(current_predicate_option(foo/2, 2, a(1,2)), x, []).
law(current_predicate_option(foo/2, 2, a), x, []).
law(current_predicate_option(foo/2, 2, f), x, [x]).
law(current_predicate_option(foo/2, 1, f), x, []).
law(current_predicate_option(foo/2, 2, b(1)), x, raises(uninstantiation_error(1))).
law(conditions(current_predicate_option(foo/2, 2, b(X)), X, C), C, [X1-[predicate_option_type(integer,X1)]]).
law(current_predicate_option(foo/2, 2, c(z)), x, []).
law(current_predicate_option(foo/2, 2, c(y)), x, [x]).
law(current_predicate_option(foo/2, 2, g(_,_)), x, [x]).
law((current_predicate_option(foo/2, 2, a(X)), X = 1), X, [1]).
law((current_predicate_option(foo/2, 2, a(X)), X = b), X, [b]).
law((current_predicate_option(foo/2, 2, a(X)), X = "s"), X, []).
law((current_predicate_option(two/3, A, O), functor(O, N, _)), A-N, [1-x,1-z,1-y,2-x,2-z,2-y]).
law((current_predicate_option(own/2, 2, O), functor(O, N, _)), N, [o,a,b,c,d,e,a,f,g]).
law((current_predicate_option(files/2, 2, O), functor(O, N, _)), N, [o,force]).
law((current_predicate_option(unqualified/2, 2, O), functor(O, N, _)), N, [o]).
law((current_predicate_option(circle/2, 2, O), functor(O, N, _)), N, [o,o]).
law((current_predicate_option(ring1/2, 2, O), functor(O, N, _)), N, [o1,o2,o1]).
law(current_predicate_option(open/4, 4, type(text)), x, [x]).
law(current_predicate_option(open/4, 4, type(txt)), x, []).
law(current_predicate_option(elsewhere:there/1, A, z(1)), A, [1]).

law(current_predicate_options(foo/2, A, L), A-L,
    [2-[f,a(atom),a(integer),b(integer),c(oneof([x,y])),d(callable),e(any),g(1,2)]]).
law(current_predicate_options(two/3, A, L), A-L, [1-[x(integer),y(integer),z(atom)],2-[x(integer),y(integer),z(atom)]]).
law(current_predicate_options(files/2, 2, L), L, [[force(boolean),o(atom)]]).
law(current_predicate_options(files/2, 1, L), L, []).
law(current_predicate_options(files/2, 2, [force(boolean)]), x, []).
law(current_predicate_options(bare/1, 1, L), L, []).
law(current_predicate_options(undeclared/1, A, L), A-L, []).
law(current_predicate_options(elsewhere:P, A, L), P-A-L, [there/1-1-[z(integer)]]).
law(current_predicate_options(close/2, A, L), A-L, [2-[force(boolean)]]).

% ----- checking an option -----
law(check_predicate_option(foo/2, 2, a(1)), x, [x]).
law(check_predicate_option(foo/2, A, a(1)), A, [2]).
law(check_predicate_option(foo/2, 1, a(1)), x, []).
law(check_predicate_option(nosuch/2, 2, a(1)), x, []).
law(check_predicate_option(bare/1, 1, a(1)), x, raises(existence_error(option, a(1)))).
law(check_predicate_option(foo/2, 2, a(x)), x, raises(type_error(integer, x))).
law(check_predicate_option(foo/2, 2, a("s")), x, raises(type_error(integer, "s"))).
law(check_predicate_option(foo/2, 2, h(1)), x, raises(existence_error(option, h(1)))).
law(check_predicate_option(foo/2, 2, a(1,2)), x, raises(existence_error(option, a(1,2)))).
law(check_predicate_option(foo/2, 2, a=1), x, raises(existence_error(option, a=1))).
law(check_predicate_option(foo/2, 2, 1), x, raises(existence_error(option, 1))).
law(check_predicate_option(foo/2, 2, b(1)), x, raises(uninstantiation_error(1))).
law(check_predicate_option(foo/2, 2, b(_)), x, [x]).
law(check_predicate_option(foo/2, 2, c(z)), x, raises(type_error(oneof([x,y]), z))).
law(check_predicate_option(foo/2, 2, f), x, [x]).
law(conditions(check_predicate_option(foo/2, 2, O), O, C), C, [a(X)-[predicate_option_type(integer,X)]]).
law(check_predicate_option(typed/1, 1, l([1,2])), x, [x]).
law(check_predicate_option(typed/1, 1, l([1|_])), x, [x]).
law(check_predicate_option(typed/1, 1, l([_])), x, raises(type_error(list_or_partial_list(integer), [_]))).
law(check_predicate_option(typed/1, 1, l([a|T])), x, raises(type_error(list_or_partial_list(integer), [a|T]))).
law(check_predicate_option(typed/1, 1, l(1)), x, raises(type_error(list_or_partial_list(integer), 1))).
law(check_predicate_option(typed/1, 1, i(1)), x, [x]).
law(check_predicate_option(typed/1, 1, i([a])), x, [x]).
law(check_predicate_option(typed/1, 1, i(a)), x, raises(type_error((integer;list(atom)), a))).
law(check_predicate_option(typed/1, 1, n(-1)), x, raises(type_error(nonneg, -1))).
law(check_predicate_option(typed/1, 1, w(4)), x, raises(type_error(between(1,3), 4))).
law(check_predicate_option(typed/1, 1, g(f(_))), x, raises(instantiation_error)).
law(check_predicate_option(typed/1, 1, k(foo)), x, [x]).
law(check_predicate_option(typed/1, 1, k(m:foo(_))), x, [x]).
law(check_predicate_option(typed/1, 1, k(1)), x, raises(type_error(callable, 1))).
law(check_predicate_option(typed/1, 1, u(1)), x, raises(existence_error(type, nosuch))).
law(check_predicate_option(typed/1, 1, u(_)), x, [x]).
law(check_predicate_option(typed/1, 1, p([a|_])), x, [x]).
law(check_predicate_option(typed/1, 1, p(a)), x, raises(type_error(list, a))).
law(check_predicate_option(typed/1, 1, m(1,_)), x, [x]).
law(check_predicate_option(typed/1, 1, m(a,_)), x, raises(type_error(integer, a))).
law(check_predicate_option(typed/1, 1, m(1,a)), x, raises(uninstantiation_error(a))).
law((numlist(1, 100000, L), check_predicate_option(typed/1, 1, l(L))), x, [x]).
law((L = [1|L], catch(check_predicate_option(typed/1, 1, l(L)), error(E, _), true), functor(E, N, _)), N, [type_error]).

% ----- the conditions on values -----
law(predicate_option_type(integer, 1), x, [x]).
law(predicate_option_type(integer, a), x, raises(type_error(integer, a))).
law((predicate_option_type(integer, V), V = 1), V, [1]).
law((predicate_option_type(integer, V), V = a), V, []).
law((predicate_option_type(nosuch, V), V = a), V, []).
law((predicate_option_type(integer, V), V = W, W = 1), V, [1]).
law((predicate_option_type(integer, V), predicate_option_type(nonneg, V), member(V, [-1,1,a])), V, [1]).
law((predicate_option_type(integer, V), predicate_option_type(integer, W), V = W), x, []).
law((predicate_option_type(integer, V), freeze(W, true), V = W, V = a), x, []).
law((predicate_option_type(integer, V), freeze(W, true), V = W, V = 1), x, [x]).
law((predicate_option_type(integer, V), predicate_option_type(nonneg, V), copy_term(V, W, C)), W-C,
    [X-[predicate_option_type(nonneg,X), predicate_option_type(integer,X)]]).
law(predicate_option_mode(output, 1), x, raises(uninstantiation_error(1))).
law(predicate_option_mode(output, _), x, [x]).
law(predicate_option_mode(input, 1), x, [x]).
law(predicate_option_mode(input, _), x, [x]).

% ----- only a directive -----
law(predicate_options(foo/2, 1, [a(integer)]), x,
    raises(context_error(nodirective, predicate_options(user:foo/2, 1, [a(integer)])))).

% ----- checking a program -----
:- dynamic told/1.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
user:message_hook(predicate_option_error(Error, Where), error, _) :-
    (   Where = clause(Clause) -> clause_property(Clause, line_count(L)), At = line(L)
    ;   Where = file_char_count(_, N), At = character(N)
    ),
    assertz(told(Error-At)).
user:message_hook(predopts_lint(What, _), informational, _) :- assertz(told(What)).
messages(Goal, List) :- retractall(told(_)), call(Goal), findall(T, retract(told(T)), List).

/* Where a call is written, counted from the beginning of the file. */
written(Text, Offset, Place) :-
    source_file(laws_here, File), read_file_to_string(File, All, []),
    once(sub_string(All, Before, _, _, Text)), Place is Before+Offset.
laws_here.

good1(X) :- foo(X, []), foo(X, [a(1),b(_)]), foo(X, [_]), foo(X, [a(_)|_]).
good2(X) :- option(nosuch(_), X), foo(1, X).
bad1 :- foo(bad1, [a(x)]).
bad2 :- foo(bad2, [nosuch(1)]).
bad3 :- foo(bad3, foo).
bad4 :- foo(bad4, [b(1)]).
bad5 :- X = [nosuch(1)], foo(bad5, X).
bad6 :- X = nosuch(1), foo(bad6, [X|_]).
bad7 :- \+ foo(bad7, [nosuch(1)]).
bad8 :- foo(bad8, [f]), foo(bad8b, [nosuch(1)]), foo(1, [nosuch(2)]).
bad9 :- findall(X, foo(X, [nosuch(1)]), _).
bad10 :- open(bad10, read, _, [typ(text)]).
bad11 :- user:foo(bad11, [nosuch(1)]).
bad12 --> [], { foo(bad12, [nosuch(1)]) }.
bad13 :- foo(1, [a(1)|bad13]).
bad14(X) :- X = 1 -> true ; foo(bad14, [nosuch(1)]).

law(messages(check_predicate_options(good1/1), M), M, [[]]).
law(messages(check_predicate_options(good2/1), M), M, [[]]).
law((messages(check_predicate_options(bad1/0), M), written("[a(x)]", 0, P), M = [E-character(P)]), E, [type_error(integer,x)]).
law((messages(check_predicate_options(bad2/0), M), written("foo(bad2, [", 10, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad3/0), M), M = [E-line(_)]), E, [type_error(list,foo)]).
law((messages(check_predicate_options(bad4/0), M), written("foo(bad4, [", 10, P), M = [E-character(P)]), E,
    [uninstantiation_error(1)]).
law((messages(check_predicate_options(bad5/0), M), written("foo(bad5, X", 10, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad6/0), M), written("foo(bad6, [", 10, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad7/0), M), written("foo(bad7, [", 10, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad8/0), M), written("foo(bad8b, [", 11, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad9/0), M), written("foo(X, [nosuch", 7, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad10/0), M), written("open(bad10, read, _, [", 21, P), M = [E-character(P)]), E,
    [existence_error(option,typ(text))]).
law((messages(check_predicate_options(bad11/0), M), written("foo(bad11, [", 11, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad12/2), M), M = [E-_]), E, [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options(bad13/0), M), M = [E-line(_)]), E, [type_error(list,[a(1)|bad13])]).
law((messages(check_predicate_options(bad14/1), M), written("foo(bad14, [", 11, P), M = [E-character(P)]), E,
    [existence_error(option,nosuch(1))]).
law((messages(check_predicate_options, M), findall(E, member(E-_, M), Es0), msort(Es0, Es), length(Es, N)), N, [14]).
law(check_predicate_options(nosuch/0), x, [x]).
law(check_predicate_options(_), x, raises(instantiation_error)).

% ----- options taken as elements of a list -----
raw1(O) :- memberchk(type(_), O), open(raw1, read, _, O).
raw2(O) :- open(raw2, read, _, [type(text)|O]).
raw3(O) :- select(type(_), O, O1), foo(O1, O).
raw4(O) :- memberchk(type(_), O).
raw5(O) :- ( memberchk(type(_), O) ; open(raw5, read, _, O) ).
raw6(O) :- foo(1, [a(1)|O]), member(type=_, O).
raw7(O) :- open(raw7, read, _, [type(text),bom(true)]), option(bom(_), O).
raw8(O) :- memberchk(X, O), print(X), foo(1, O).

law(messages(check_raw_option_access(raw1/1), M), M,
    [[raw_option_access(user:memberchk(type(X),_),type(X))]]).
law(messages(check_raw_option_access(raw2/1), M), M, [[prepend_override(system:open/4,[type(text)])]]).
law(messages(check_raw_option_access(raw3/1), M), M, [[raw_option_access(user:select(type(X),_,_),type(X))]]).
law(messages(check_raw_option_access(raw4/1), M), M, [[]]).
law(messages(check_raw_option_access(raw5/1), M), M, [[]]).
law(messages(check_raw_option_access(raw6/1), M), M, [[raw_option_access(user:member(type=X,_),type=X)]]).
law(messages(check_raw_option_access(raw7/1), M), M, [[]]).
law(messages(check_raw_option_access(raw8/1), M), M, [[]]).

% ----- declarations at run time -----
law((assert_predicate_options(run:p/2, 1, [a(integer)], A), assert_predicate_options(run:p/2, 1, [a(integer)], B),
     assert_predicate_options(run:p/2, 2, [a(integer)], C)), A-B-C, [true-false-true]).
law(assert_predicate_options(run:p/2, 1, [a(integer)], false), x, [x]).
law(assert_predicate_options(run:p/2, 1, [b(integer)], false), x, []).
law(assert_predicate_options(run:p/2, 1, [b(-integer)], _), x, [x]).
law(assert_predicate_options(run:q/1, 1, [z(any)], true), x, [x]).
law(assert_predicate_options(run:p/2, 1, _, _), x, raises(instantiation_error)).
law(assert_predicate_options(run:p/2, 1, [_], _), x, raises(instantiation_error)).
law(assert_predicate_options(_, 1, [], _), x, raises(instantiation_error)).
law(current_predicate_option(run:p/2, 1, b(1)), x, raises(uninstantiation_error(1))).
law(current_option_arg(run:P, A), P-A, [p/2-1,p/2-2,q/1-1]).
law(derived_predicate_options(run:P, A, L), P-A-L,
    [p/2-1-[a(integer),b(-integer)], p/2-2-[a(integer),b(-integer)], q/1-1-[z(any)]]).
law(derived_predicate_options(foo/2, _, L), L, []).

% ----- finding declarations -----
:- dynamic(found:[opens/2, uses/2, passes/2, conses/2, rest/2, select/2, inner/1, branch/1, nothing/1, closes/3]).
found:opens(F, Options) :- open(F, read, S, Options), close(S).
found:uses(X, Options) :- option:option(a(X), Options), option:option(b(_), Options, 1), option:option(d, Options).
found:passes(X, Options) :- found:uses(X, Options), found:inner(Options).
found:conses(X, Options) :- found:uses(X, [z(1)|Options]).
found:rest(X, Options) :- option:select_option(c(X), Options, Rest), found:opens(X, Rest).
found:select(X, Options) :- option:select_option(c(X), Options, Rest), open(X, read, _, Rest).
found:inner(Options) :- \+ option:option(i(_), Options).
found:branch(Options) :- ( fail -> true ; option:option(i(_), Options) ).
found:nothing(Options) :- lists:memberchk(i(_), Options).
found:closes(X, O1, O2) :- option:option(p(X), O1), O2 = O1.

found(PI, A, L) :- derive_predicate_options, derived_predicate_options(found:PI, A, L).
law(found(uses/2, A, L), A-L, [2-[a(any),b(any)]]).
law(found(opens/2, A, L), A-L, [2-[pass_to(system:open/4,4)]]).
law(found(inner/1, A, L), A-L, [1-[i(any)]]).
law(found(passes/2, A, L), A-L, [2-[a(any),b(any),i(any)]]).
law(found(conses/2, A, L), A-L, [2-[a(any),b(any)]]).
law((found(rest/2, A, L), member(O, L), functor(O, N, _), memberchk(N, [c,create,type,wait,pass_to])), A-N,
    [2-c,2-create,2-type,2-wait]).
law(found(select/2, A, L), A-L, [2-[c(any),pass_to(system:open/4,4)]]).
law(found(branch/1, A, L), A-L, []).
law(found(nothing/1, A, L), A-L, []).
law((found(opens/2, 2, _), current_predicate_option(found:opens/2, 2, type(text))), x, [x]).
law((derive_predicate_options, derived_predicate_options(foo/2, _, L)), L, []).
law((retractall_predicate_options, derived_predicate_options(found:opens/2, _, L)), L, []).
law((retractall_predicate_options, current_option_arg(foo/2, A)), A, [2]).

% A sentence that is rewritten to the declaration, as one is.
term_expansion(stated_options, (:- predicate_options(stated/2, 2, [s(integer)]))).
stated_options.
stated(_, _).
law(current_option_arg(stated/2, A), A, [2]).
law(predicate_options(stated/2, 2, [s(integer)]), x, raises(context_error(nodirective, predicate_options(user:(stated/2), 2, [s(integer)])))).

% A declaration can come from another directive. A call within a directive declares nothing,
% wherever that directive came from.
term_expansion((:- more_options), (:- predicate_options(more/2, 2, [m(integer)]))).
:- more_options.
more(_, _).
:- dynamic refused/1.
declare_within(PI) :-
    catch(predicate_options(PI, 1, [w(integer)]), error(Error, _), assertz(refused(Error))).
term_expansion(within, (:- declare_within(inner/1))).
within.
:- declare_within(outer/1).
law(current_predicate_options(more/2, 2, L), L, [[m(integer)]]).
law(refused(E), E, [context_error(nodirective, predicate_options(user:inner/1, 1, [w(integer)])),
                    context_error(nodirective, predicate_options(user:outer/1, 1, [w(integer)]))]).
law(current_predicate_options(inner/1, A, L), A-L, []).

:- initialization(( check_laws(predicate_options), halt )).
