% read_clause/3: the clauses of a text one by one.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- multifile user:message_hook/3, prolog:comment_hook/4.
:- dynamic user:message_hook/3, prolog:comment_hook/4, said/1.

% What is said while a goal runs.
saying(Goal, Said) :-
    retractall(said(_)),
    setup_call_cleanup(
        asserta((user:message_hook(Term, Kind, _) :- Kind \== silent, assertz(said(Kind-Term))), Ref),
        ( call(Goal) -> true ; assertz(said(failed)) ),
        erase(Ref)),
    findall(S, retract(said(S)), Said).

reading(Text, Options, Clause) :-
    setup_call_cleanup(open_string(Text, S), read_clause(S, Clause, Options), close(S)).
all(Text, Options, Clauses) :-
    setup_call_cleanup(open_string(Text, S), clauses(S, Options, Clauses), close(S)).
clauses(S, Options, Clauses) :-
    read_clause(S, Clause, Options),
    (   Clause == end_of_file -> Clauses = [] ; Clauses = [Clause|Rest], clauses(S, Options, Rest)   ).

law(all("a :- b.\nc(_X, _) --> d.\n:- e.\n\"s\".", [], L), L, [[(a :- b), (c(_,_) --> d), (:- e), "s"]]).
law(all("", [], L), L, [[]]).
law(all("% only\n", [], L), L, [[]]).
law(reading("a(X,_Y) :- b(X).", [variable_names(N)], C), N-C, [['X'=X,'_Y'=Y]-(a(X,Y) :- b(X))]).
law(reading("b. a.", [term_position(P), subterm_positions(T)], _), P-T, ['$stream_position'(0,1,0,0)-(0-1)]).
law((reading("% c\na.", [comments(L)], _), L = [P-C], arg(1, P, At)), At-C, [0-"% c"]).
law(reading("a.", [comments(C)], _), C, [[]]).
law(reading("Foo.", [var_prefix(true)], C), C, ['Foo']).
law(reading("a(1).", [], a(X)), X, [1]).
law(reading("a(1).", [], b), x, []).
law(reading("a.", [term_position(a)], _), x, []).
law(reading("a.", _{variable_names:N}, _), N, [[]]).
law(reading("a.", [variable_names(M), variable_names(N)], _), M-N, [_-[]]).
law(reading("a(1,_X,_X).", [variables(V), singletons(S), nosuch(_)], _), V-S, [_-_]).

% What is no term is reported and passed over, or whatever the option says.
law((saying(reading("a b.\nc(.\nd.", [], C), S), errors(S, Es)), C-Es, [d-[operator_expected, end_of_clause]]).
law((saying(reading("a b.\nc(.\nd.", [syntax_errors(dec10)], C), S), errors(S, Es)), C-Es,
    [d-[operator_expected, end_of_clause]]).
law((saying(reading("a b.\nc.", [syntax_errors(fail)], _), S), errors(S, Es)), Es, [[operator_expected, failed]]).
law((saying(reading("a b.\nc.", [syntax_errors(nosuch)], _), S), errors(S, Es)), Es, [[operator_expected, failed]]).
law((saying(reading("a b.\nc.", [syntax_errors(quiet)], _), S), errors(S, Es)), Es, [[failed]]).
law((saying(reading("a b", [], C), S), errors(S, Es)), C-Es, [end_of_file-[end_of_file]]).
law(reading("a b.\nc.", [syntax_errors(error)], _), x, raises(syntax_error(operator_expected))).

errors(Said, Errors) :- maplist(what, Said, Errors).
what(failed, failed).
what(error-error(syntax_error(E), _), E).

law(reading("a.", _, _), x, raises(instantiation_error)).
law(reading("a.", foo, _), x, raises(type_error(list, foo))).
law(reading("a.", [comments(_)|foo], _), x, raises(type_error(list, foo))).
law(reading("a.", [_], _), x, raises(instantiation_error)).
law(reading("a.", [1], _), x, raises(type_error(option, 1))).
law(reading("a.", [syntax_errors], _), x, raises(type_error(option, syntax_errors))).
law(reading("a.", [syntax_errors(1)], _), x, raises(type_error(atom, 1))).
law(reading("a.", [syntax_errors(_)], _), x, raises(instantiation_error)).
law(reading("a.", [process_comment(maybe)], _), x, raises(type_error(bool, maybe))).
law(reading("a.", [var_prefix(maybe)], _), x, raises(domain_error(var_prefix, maybe))).
law(read_clause(_, _, foo), x, raises(instantiation_error)).
law(read_clause(nosuch, _, foo), x, raises(existence_error(stream, nosuch))).
law(read_clause(user_output, _, foo), x, raises(permission_error(read, stream, user_output))).

% A hook sees the comments before a clause. What it binds is lost, and it may
% fail.
hooked(Text, Options, Clause, Seen) :-
    retractall(said(_)),
    setup_call_cleanup(asserta((prolog:comment_hook(Cs, P, C, V) :- saw(Cs, P, C, V)), Ref),
                       reading(Text, Options, Clause), erase(Ref)),
    findall(S, retract(said(S)), Seen).
saw(Comments, Position, Clause, Names) :-
    findall(Text, member(_-Text, Comments), Texts), arg(2, Position, Line),
    assertz(said(Texts-Line-Clause-Names)), Clause = a(1), fail.
law(hooked("% one\n/* two */ a(_X). % three\n", [], C, S), C-S, [a(_)-[["% one", "/* two */"]-2-a(_)-[]]]).
law(hooked("% one\na(_X).", [variable_names(_)], _, S), S, [[["% one"]-2-a(X)-['_X'=X]]]).
law(hooked("a(_X).", [], _, S), S, [[]]).
law(hooked("% one\na(_X).", [process_comment(false)], _, S), S, [[]]).
law((hooked("% one\na(_X).", [comments(L), process_comment(true)], _, S), length(L, N)), N-S, [1-[]]).
law((asserta((prolog:comment_hook(_, _, _, _) :- throw(oops)), Ref),
     catch(reading("% one\na.", [], _), Ball, true), erase(Ref)), Ball, [oops]).
law((asserta((prolog:comment_hook(_, _, _, _) :- true), Ref),
     saying(reading("a b.\nc.", [], _), S), erase(Ref), errors(S, Es)), Es, [[operator_expected, failed]]).

:- initialization(( check_laws(reading), halt )).
