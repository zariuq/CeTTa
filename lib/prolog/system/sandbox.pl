/* What library(sandbox) has to believe. It looks into the clauses of the
 * predicates that a goal calls, but not into what is written in C, nor into a
 * built-in whose clauses call predicates of their own. */
:- module(system_sandbox, ['$safe_meta'/2]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(occurs)).
:- autoload(library(yall)).

/* '$safe_meta'(+Goal, -Called): Goal, with the module that defines it, does no
 * harm if none of the goals Called does. */
'$safe_meta'(Module:Goal, Called) :- calls(Module, Goal, Called).

calls(system, Goal, Called) :- ( harmless(Goal) -> Called = [] ; runs(Goal, Called) ).
calls(error, must_be(_, _), []).
calls(error, is_of_type(_, _), []).
calls(error, current_type(_, _, _), []).
calls(solution_sequences, findnsols(_, _, Goal, _), [Goal]).
calls(solution_sequences, findnsols(_, _, Goal, _, _), [Goal]).
calls(date, parse_time(_, _), []).
calls(date, parse_time(_, _, _), []).
calls(gensym, gensym(_, _), []).
calls(prolog_clause, predicate_name(_, _), []).
calls(prolog_versions, cmp_versions(_, _, _), []).
calls(prolog_versions, require_version(_, _, _), []).
calls(aggregate, aggregate_all(_, Goal, _), [Goal]).
calls(aggregate, aggregate_all(_, _, Goal, _), [Goal]).
calls(aggregate, foreach(Generator, Goal), [Generator, Goal]).
calls(intercept, intercept(Goal, _, Handler), [Goal, Handler]).
calls(intercept, intercept(Goal, _, Handler, Argument), [Goal, call(Handler, Argument)]).
calls(intercept, intercept_all(_, Goal, _, _), [Goal]).
calls(intercept, nb_intercept_all(_, Goal, _, _), [Goal]).
calls(intercept, send_signal(_), []).
calls(intercept, send_silent_signal(_), []).
calls(prolog_debug, assertion(Goal), [Goal]).
calls(prolog_debug, debugging(_, _), []).
calls(prolog_debug, list_debug_topics, []).
calls(prolog_debug, list_debug_topics(_), []).
calls(yall, Call, [Goal]) :-
    Call =.. [Operator, Left, Body|Arguments], memberchk(Operator, [>>, /]),
    Lambda =.. [Operator, Left, Body],
    lambda_calls(Lambda, Arguments, Goal).

harmless($).
harmless('$head_name_arity'(_, _, _)).
harmless('$pi_head'(_, _)).
harmless('$text'(_, _, _, _)).
harmless(copy_term(_, _, _)).
harmless(dcg_translate_rule(_, _)).
harmless(default_module(_, _)).
harmless(dif(_, _)).
harmless(gc_file_search_cache(_)).
harmless(predicate_property(Goal, _)) :- callable(Goal), Goal \= _:_.
harmless(stream_position_data(_, _, _)).
harmless(strip_module(_, _, _)).
harmless(term_size(_, _)).

runs($(Goal), [Goal]).
runs('$suspend'(Goal, _), [Goal]).
runs(findall(_, Goal, _, _), [Goal]).
runs(forall(Condition, Action), [Condition, Action]).
runs(format(Format), [format(Format, [])]).
runs(freeze(_, Goal), [Goal]).
runs(ignore(Goal), [Goal]).
runs(not(Goal), [Goal]).
runs(once(Goal), [Goal]).
runs(term_string(_, _, Options), [write_term(_, Options)]).
runs(apply(Goal, Arguments), [Call]) :- closure(Goal, Arguments, Call).
runs(Call, [Goal]) :- Call =.. [call, Goal0|Arguments], closure(Goal0, Arguments, Goal).
runs('.'(Dict, Function, Value), Goals) :- function(Function, Dict, Value, Goals).
runs(print_message(_, Message), Goals) :-
    ( var(Message) -> instantiation_error(Message) ; acyclic_term(Message) ),
    findall(Term, ( sub_term(Term, Message), nonvar(Term), Term = format(_, _) ), Goals).

% Check a closure for all values at the additional argument positions.
% Positions already supplied inside the closure retain their bindings.
closure(Goal, Args, Call) :-
    ( is_list(Args) -> length(Args,N),length(Fresh,N),extended(Goal,Fresh,Call)
    ; instantiation_error(Args) ).

extended(Goal, Arguments, _) :- ( var(Goal) ; \+ is_list(Arguments) ), !, instantiation_error(Goal).
extended(Module:Goal, Arguments, Module:Call) :- !, extended(Goal, Arguments, Call).
extended(Goal, Arguments, Call) :-
    Goal =.. [Name|Front], append(Front, Arguments, All), Call =.. [Name|All].

/* A key, or a function that every dict has; any other belongs to the module that
 * the tag of the dict names. */
function(Function, _, _, _) :- var(Function), !, instantiation_error(Function).
function(Key, _, _, []) :- atomic(Key), !.
function(Function, _, _, []) :- memberchk(Function, [get(_), get(_, _), put(_), put(_, _)]), !.
function(Function, Dict, Value, [Tag:Goal]) :-
    ( is_dict(Dict, Tag), atom(Tag) -> extended(Function, [Dict, Value], Goal) ; instantiation_error(Dict) ).
