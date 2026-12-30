/* Observe the conditions of one proof. A plain answer has no open
 * premises. Expanding a condition reads existing tables without running
 * any of their clauses again. */
:- module(wfs, [call_delays/2, call_residual_program/2,
                answer_residual/2, delays_residual_program/2, op(900,fy,tnot)]).
:- autoload(library(nb_set)).
:- autoload(library(lists)).
:- meta_predicate call_delays(0,:), call_residual_program(0,:),
                  answer_residual(:,:), delays_residual_program(:,:).

call_delays(Goal, Output) :-
    strip_module(Output, Module, Delays),
    '$condition_count'(Start),
    call(Goal),
    '$conditions'(Start, Module, Delays).

call_residual_program(Goal, Output) :-
    strip_module(Output, Module, Program),
    call_delays(Goal, Module:Delays),
    delays_residual_program(Module:Delays, Module:Program).

answer_residual(Answer, Output) :-
    strip_module(Answer, Home, Spec),
    strip_module(Output, Context, Body),
    (   nonvar(Spec), Spec = Module:Goal
    ->  M = Module, Head = Goal
    ;   M = Home, Head = Spec
    ),
    (   var(Head), \+ \+ predicate_property(M:_, tabled)
    ->  '$tables'(_, _, Tables)
    ;   nonvar(Head), predicate_property(M:Head, tabled)
    ->  functor(Head, Name, Arity), '$tables'(Name, Arity, Tables)
    ;   throw(error(permission_error(answer_residual,non_tabled_procedure,M:Head),_))
    ),
    member(Place-(M:_), Tables),
    '$answer_condition'(Place, Head, Context, Body).

delays_residual_program(Delays, Output) :-
    strip_module(Delays, M, Body),
    strip_module(Output, Context, Program),
    empty_nb_set(Seen),
    expand([M:Body], Context, Seen, Program).

% Several answers can share the same open dependency, even cyclically.
% Expand each variant once in the order of its first occurrence.
expand([], _, _, []).
expand([Next|Rest], Context, Seen, Program) :-
    ( Next = row(M,Goal,Body) -> Supplied = yes
    ; strip_module(Next, M, Goal), Supplied = no ),
    (   var(Goal)
    ->  throw(error(instantiation_error,_))
    ;   ( Goal == true ; Goal == undefined )
    ->  More = Rest, Program = Tail
    ;   pair(Goal, A, B)
    ->  More = [M:A,M:B|Rest], Program = Tail
    ;   Goal = tnot(G)
    ->  negative(M:G, Context, Seen, Rest, More), Program = Tail
    ;   term_attvars(Goal, [_|_])
    ->  throw(error(type_error(free_of_attvar,M:Goal),_))
    ;   add_nb_set(M:Goal, Seen, New),
        (   New == true
        ->  visible(M, Goal, Context, Head),
            Program = [(Head :- Body)|Tail],
            (   Supplied == yes
            ->  More = [Context:Body|Rest]
            ;   table_for(M, Goal, Place)
            ->  once(( '$answer_condition'(Place, Row, Context, Body),
                       subsumes_term(Row, Goal), Row = Goal )),
                More = [Context:Body|Rest]
            ;   Body = '???', More = Rest
            )
        ;   Program = Tail, More = Rest
        )
    ),
    expand(More, Context, Seen, Tail).

pair((A,B), A, B).
pair((A;B), A, B).

% Negation reads whether the family has any answer. Its argument need
% not itself be a row. Explain every matching row without binding the
% existential variables of the question to the first witness.
negative(Q, Context, Seen, Rest, More) :-
    strip_module(Q, M, Head),
    (   nonvar(Head), \+ ground(Head), term_attvars(Head, []),
        '$table_variant'(M, Head, Place)
    ->  add_nb_set(family(M,Head), Seen, New),
        (   New == true
        ->  findall(Row-Body, '$answer_condition'(Place,Row,Context,Body), Rows),
            instances(Rows, M, Head, Rest, More)
        ;   More = Rest
        )
    ;   More = [Q|Rest]
    ).
instances([], _, _, Rest, Rest).
instances([Row-Body|Rows], M, Head, Rest, [row(M,Row,Body)|More]) :-
    ( Row =@= Head -> Row = Head ; true ),
    instances(Rows, M, Head, Rest, More).

% Prefer the exact variant. A ground instance can also have been
% produced while enumerating a more general call.
table_for(M, Goal, Place) :- '$table_variant'(M, Goal, Place), !.
table_for(M, Goal, Place) :-
    nonvar(Goal), functor(Goal, Name, Arity),
    '$tables'(Name, Arity, Tables),
    member(Place-(M:General), Tables),
    subsumes_term(General, Goal).

visible(M, Goal, Context, Head) :-
    ( M == Context -> Head = Goal ; M == system -> Head = Goal ; Head = M:Goal ).
