/* Whether a goal can only compute and answer. safe_goal/1 follows the calls from the goal
 * through the clauses of the program and of the libraries, and runs none of them. What
 * is not written in clauses it has to know. The tables below name the built-ins that
 * touch nothing outside of the computation, and those that do no more than call the
 * goals they are given. Everything else is refused. The answer is about the program as
 * it stands. Whoever lets others change it has to ask again, and sets the limits of time
 * and memory. */
:- module(sandbox, [safe_goal/1, safe_call/1]).
:- autoload(library(error), [instantiation_error/1, type_error/2, permission_error/3]).
:- autoload(library(apply), [foldl/4, maplist/3, maplist/4]).
:- autoload(library(lists), [append/3, member/2]).
:- autoload(library(occurs), [sub_term/2]).
:- autoload(library(prolog_format), [format_types/2]).
:- autoload(library(terms), [term_subsumer/3]).
:- autoload(library(yall)).
:- meta_predicate safe_goal(:), safe_call(0).

/* A program can add what it knows of its own predicates. */
:- multifile safe_primitive/1, safe_meta_predicate/1, safe_meta/2, safe_meta/3,
    safe_global_variable/1, safe_prolog_flag/1, safe_prolog_flag/2, safe_output/1,
    safe_directive/1, safe_source_directive/1.

safe_goal(Qualified) :-
    copy_term_nat(Qualified, Copy),
    ( acyclic_term(Copy) -> true ; refused(Copy, []) ),
    strip_module(Copy, Home, Goal),
    trie_new(Calls), trie_new(Key),
    check(Goal, Home, seen(Calls, Key), []).

safe_call(Qualified) :-
    ( term_attvars(Qualified, []) -> true ; refused(Qualified, []) ),
    safe_goal(Qualified),
    call(Qualified).

/* The goals that lead to the one in question come with the error. */
refused(Goal, Path) :- error(permission_error(call, sandboxed, Goal), Goal, Path).
unknown(Goal, Path) :- error(instantiation_error, Goal, Path).
missing(Goal, Path) :- error(existence_error(procedure, Goal), Goal, Path).
error(Error0, Goal0, Path0) :-
    shown(Error0-Goal0-Path0, Error-Goal-Path),
    throw(error(Error, sandbox(Goal, Path))).

/* An argument that is given with the module of the caller has in(Key, Module) for it.
 * This goal may be private to that module, while one that the program itself qualifies
 * has to be given away by the other. No program can have the key. */
owned(Module, seen(_, Key), Kind, X0, X) :-
    (   ( integer(Kind) ; memberchk(Kind, [:, ^, //]) ), \+ ( nonvar(X0), X0 = _:_ )
    ->  X = in(Key, Module):X0
    ;   X = X0
    ).
owner(in(Key, Module), seen(_, Own), Module) :- Key == Own.
unowned(X0, Seen, Module0, X, Module) :-
    (   nonvar(X0), X0 = Owner:X1, nonvar(Owner), owner(Owner, Seen, Module1)
    ->  unowned(X1, Seen, Module1, X, Module)
    ;   X = X0, Module = Module0
    ).
shown(Term, Term) :- \+ compound(Term), !.
shown(in(Key, Module), Module) :- blob(Key, _), !.
shown(Term0, Term) :- Term0 =.. [Name|Terms0], maplist(shown, Terms0, Terms), Term =.. [Name|Terms].

/* check(+Goal, +Module, +Seen, +Path): Seen has the calls whose clauses were looked at. An
 * error ends everything, so that one that is still being looked at counts, too. */
check(Goal, Module, Seen, Path) :-
    (   var(Goal) -> unknown(Goal, Path)
    ;   Goal = Other:Inner -> of_module(Other, Inner, Module, Seen, Path)
    ;   callable(Goal) -> local(Goal, Module, Seen, Path)
    ;   type_error(callable, Goal)
    ).

/* Another module is entered by what it gives away. */
of_module(Other, Inner, Module, Seen, Path) :-
    (   ( var(Other) ; var(Inner) ) -> unknown(Other:Inner, Path)
    ;   owner(Other, Seen, Caller) -> check(Inner, Caller, Seen, Path)
    ;   \+ atom(Other) -> refused(Other:Inner, Path)
    ;   ( Other == Module ; Other == system ; Inner = _:_ ) -> check(Inner, Other, Seen, Path)
    ;   \+ callable(Inner) -> type_error(callable, Inner)
    ;   \+ current_module(Other) -> refused(Other:Inner, Path)
    ;   \+ predicate_property(Other:Inner, defined) -> missing(Other:Inner, Path)
    ;   ( predicate_property(Other:Inner, exported) ; predicate_property(Other:Inner, public) )
    ->  local(Inner, Other, Seen, Path)
    ;   refused(Other:Inner, Path)
    ).

local(Goal, Module, Seen, Path) :-
    (   predicate_property(Module:Goal, imported_from(Owner)) -> true
    ;   predicate_property(Module:Goal, defined) -> Owner = Module
    ;   missing(Module:Goal, Path)
    ),
    (   Owner == system -> Shown = Goal ; Shown = Owner:Goal   ),
    functor(Goal, Name, Arity),
    (   solver(Owner) -> true
    ;   harmless(Owner, Names), memberchk(Name/Arity, Names) -> true
    ;   predicate_property(Owner:Goal, wrapped(By)), By \== [table] -> refused(Shown, Path)
    ;   ( safe_primitive(Owner:Goal) ; Owner == system, safe_primitive(Goal) ) -> true
    ;   calls(Owner, Goal, Module, Seen, Calls0)
    ->  (   control(Goal) -> Path1 = Path ; Path1 = [Shown|Path]   ),
        (   Calls0 == no -> refused(Shown, Path)
        ;   Calls0 = what(Missing) -> unknown(Missing, Path1)
        ;   Calls0 = in(Other, Calls) -> each(Calls, Other, Seen, Path1)
        ;   each(Calls0, Module, Seen, Path1)
        )
    ;   \+ predicate_property(Owner:Goal, dynamic),
        ( Owner == system ; predicate_property(Owner:Goal, foreign) )
    ->  refused(Shown, Path)
    ;   predicate_property(Owner:Goal, meta_predicate(Kinds))
    ->  Goal =.. [_|Arguments0], Kinds =.. [_|Kinds1],
        maplist(owned(Module, Seen), Kinds1, Arguments0, Arguments),
        Goal1 =.. [Name|Arguments],
        clauses(Goal1, Owner, Seen, Path)
    ;   predicate_property(Owner:Goal, transparent), Owner \== Module -> refused(Shown, Path)
    ;   clauses(Goal, Owner, Seen, Path)
    ).
control((_,_)).
control((_;_)).
control((_->_)).
control((_*->_)).
control(\+_).

each([], _, _, _).
each([Goal|Goals], Module, Seen, Path) :-
    check(Goal, Module, Seen, Path),
    each(Goals, Module, Seen, Path).

/* A call of a predicate that is being looked at is followed if it is smaller than the one
 * around it, as with a list of goals. Otherwise the two are looked at together, by what
 * they have in common. That is as small, and more general or covered already, so that
 * this ends. */
clauses(Goal0, Module, Seen, Path) :-
    functor(Goal0, Name, Arity),
    (   member(Owner:Earlier, Path), Owner == Module, functor(Earlier, Name, Arity)
    ->  weight(Earlier, 0, Most), weight(Goal0, 0, Weight),
        ( Weight < Most -> Goal = Goal0 ; term_subsumer(Earlier, Goal0, Goal) )
    ;   Goal = Goal0
    ),
    Seen = seen(Calls, _),
    (   trie_insert(Calls, Module:Goal)
    ->  copy_term(Goal, Head),
        '$table_calls'(Module:Head, Joined),
        each(Joined, Module, Seen, [Module:Head|Path]),
        forall(clause(Module:Goal, Body), check(Body, Module, Seen, [Module:Head|Path]))
    ;   true
    ).
weight(Term, N0, N) :-
    ( compound(Term) -> N1 is N0+1, Term =.. [_|Terms], foldl(weight, Terms, N1, N) ; N = N0 ).

/* What touches nothing outside of the computation. All of a solver only adds
 * constraints to variables. */
solver(clpfd).
solver(clpb).
solver(clp_distinct).
solver(simplex).
harmless(system, [
    % control
    true/0, fail/0, false/0, !/0, repeat/0, throw/1, abort/0, cancel_halt/1, undefined/0,
    answer_count_restraint/0, radial_restraint/0, sleep/1, thread_self/1,
    % kinds of terms
    var/1, nonvar/1, atom/1, string/1, number/1, integer/1, float/1, rational/1, rational/3, atomic/1,
    compound/1, callable/1, is_list/1, is_dict/1, is_dict/2, blob/2, is_address/1, is_stream/1,
    ground/1, nonground/2, acyclic_term/1, cyclic_term/1, attvar/1,
    % comparison
    (=)/2, (\=)/2, (==)/2, (\==)/2, (=@=)/2, (\=@=)/2, (@<)/2, (@=<)/2, (@>)/2, (@>=)/2, compare/3,
    unify_with_occurs_check/2, unifiable/3, subsumes_term/2, dif/2, (?=)/2,
    % arithmetic
    (is)/2, (<)/2, (>)/2, (=<)/2, (>=)/2, (=:=)/2, (=\=)/2, between/3, succ/2, plus/3, bounded_number/3,
    float_class/2, float_parts/4, nth_integer_root_and_remainder/4, current_arithmetic_function/1,
    % terms
    functor/3, functor/4, arg/3, (=..)/2, compound_name_arity/3, compound_name_arguments/3,
    copy_term/2, copy_term/3, copy_term/4, copy_term_nat/2, duplicate_term/2, setarg/3, nb_setarg/3,
    nb_linkarg/3, term_variables/2, term_variables/3, term_singletons/2, term_attvars/2, numbervars/3,
    numbervars/4, var_property/2, term_size/2, size_abstract_term/3, term_hash/2, term_hash/4,
    variant_hash/2, variant_sha1/2, get_attr/3, get_attrs/2, del_attr/2, del_attrs/1,
    residual_goals/1, term_to_atom/2, atom_to_term/3, term_string/2, '$head_name_arity'/3, '$pi_head'/2,
    % lists
    length/2, memberchk/2, sort/2, sort/4, msort/2, predsort/3, keysort/2,
    % dicts
    dict_create/3, dict_pairs/3, get_dict/3, get_dict/5, put_dict/3, put_dict/4, del_dict/4,
    select_dict/3, (:<)/2, (>:<)/2, b_set_dict/3, nb_set_dict/3, nb_link_dict/3,
    % text
    atom_codes/2, atom_chars/2, atom_length/2, atom_concat/3, atom_number/2, atom_string/2, atom_prefix/2,
    atomic_concat/3, atomic_list_concat/2, atomic_list_concat/3, atomics_to_string/2,
    atomics_to_string/3, char_code/2, char_type/2, code_type/2, name/2, number_codes/2, number_chars/2,
    number_string/2, string_codes/2, string_chars/2, string_code/3, string_length/2, string_concat/3,
    string_lower/2, string_upper/2, downcase_atom/2, upcase_atom/2, split_string/4, sub_atom/5,
    sub_string/5, sub_atom_icasechk/3, string_bytes/3, string_to_atom/2, writeln/1, '$text'/4,
    % names of files, not the files
    file_base_name/2, file_directory_name/2, file_name_extension/3, gc_file_search_cache/1,
    % time
    get_time/1, stamp_date_time/3, date_time_stamp/2, statistics/2,
    % what the system knows of itself
    current_prolog_flag/2, current_op/3, b_getval/2, nb_getval/2, nb_current/2, compiling/0,
    default_module/2, import_module/2, strip_module/3, stream_position_data/3, dcg_translate_rule/2,
    predicate_option_mode/2, predicate_option_type/2, license/0, license/2, known_licenses/0, version/0,
    % tables
    abolish_all_tables/0, abolish_table_subgoals/1, current_table/2, trie_gen_compiled/2,
    trie_gen_compiled/3
]).
harmless(lists, [
    member/2, memberchk/2, append/2, append/3, reverse/2, select/3, nth0/3, nth1/3, last/2, numlist/3,
    permutation/2, subseq/3
]).
harmless(strings, [dedent_lines/3, indent_lines/3, string_lines/2, string/4]).
harmless(dcg_basics, [string_without/4]).
harmless(csv, [csv/3, csv/4]).
harmless(json, [is_json_term/1, is_json_term/2, json/4]).
harmless(lazy_lists, [lazy_list_length/2, lazy_list_materialize/1]).
harmless(ansi_term, [ansi_sgr/2]).
harmless(settings, [setting/2]).
harmless(process, [is_process/1, process_id/1]).
harmless(prolog_xref, [xref_current_source/1, xref_hook/1, xref_meta/2]).
harmless(error, [must_be/2, is_of_type/2, current_type/3]).
harmless(date, [parse_time/2, parse_time/3]).
harmless(gensym, [gensym/2]).
harmless(random, [
    random/1, random/3, random_between/3, random_member/2, random_select/3, random_permutation/2,
    randseq/3, randset/3, maybe/0, maybe/1, maybe/2, random_perm2/4, random_subseq/3, random_numlist/4
]).
harmless(prolog_clause, [predicate_name/2]).
harmless(prolog_versions, [cmp_versions/3, require_version/3]).
harmless(prolog_debug, [debugging/1, debugging/2, list_debug_topics/0, list_debug_topics/1]).
harmless(intercept, [send_signal/1, send_silent_signal/1]).
harmless(crypto_hash, [sha_hash/3, hash_atom/2]).
harmless(uuid, [is_uuid/1, uuid/1, uuid/2, uuid_property/2]).
harmless(unicode, [
    unicode_casefold/2, unicode_map/3, unicode_nfc/2, unicode_nfd/2, unicode_nfkc/2,
    unicode_nfkc_casefold/2, unicode_nfkd/2, unicode_version/1, unicode_property/2
]).

/* What calls no more than the goals it is given, as its declaration says. */
runs(system, [
    (',')/2, (;)/2, (->)/2, (*->)/2, (\+)/1, call/1, call/2, call/3, call/4, call/5, call/6, call/7, call/8,
    once/1, ignore/1, not/1, forall/2, findall/3, findall/4, bagof/3, setof/3, catch/3,
    catch_with_backtrace/3, call_cleanup/2, setup_call_cleanup/3, setup_call_catcher_cleanup/4,
    freeze/2, tnot/1, not_exists/1, tabled_call/1, call_residue_vars/2, call_with_depth_limit/3,
    call_with_inference_limit/3, findnsols/4, findnsols/5, at_halt/1, undo/1, ($)/1, '$suspend'/2
]).
runs(solution_sequences, [
    limit/2, offset/2, call_nth/1, call_nth/2, order_by/2, distinct/1, distinct/2, reduced/1, reduced/3,
    group_by/4, findnsols/4, findnsols/5
]).
runs(aggregate, [
    aggregate/3, aggregate/4, aggregate_all/3, aggregate_all/4, foreach/2, foldall/4
]).
runs(apply, [
    maplist/2, maplist/3, maplist/4, maplist/5, maplist/6, maplist/7, include/3, exclude/3, partition/4,
    partition/6, foldl/4, foldl/5, foldl/6, foldl/7, foldr/4, scanl/4, scanl/5, scanl/6, scanl/7,
    convlist/3, forall/2
]).
runs(intercept, [intercept/3, intercept/4, intercept_all/4, nb_intercept_all/4]).
runs(prolog_debug, [assertion/1]).
runs(prolog_statistics, [time/1, call_time/2, call_time/3]).
runs(time, [call_with_time_limit/2, call_with_time_limit/3]).

/* calls(+Owner, +Goal, +Module, +Seen, -Calls): the goals that a call can run, in(M, Goals) if
 * they are those of a module, no if it is refused, or what(X) if that depends on X. */
calls(Owner, Goal, _, _, Calls) :-
    functor(Goal, Name, Arity),
    (   runs(Owner, Names), memberchk(Name/Arity, Names) -> true
    ;   safe_meta_predicate(Owner:Name/Arity) -> true
    ;   Owner == system, safe_meta_predicate(Name/Arity)
    ), !,
    declared(Owner:Goal, Calls).
calls(system, Goal, Module, Seen, Calls) :-
    (   ( database(Goal, Subject, Kind) ; Goal = predicate_property(Subject, _), Kind = known )
    ->  !, unowned(Subject, Seen, Module, Plain, Home), about(Kind, Plain, Home, Calls)
    ;   grammar(Goal, Body, List, Rest)
    ->  !, unowned(Body, Seen, Module, Plain, Home),
        ( var(Plain) -> instantiation_error(Plain) ; true ),
        '$expand_phrase'(phrase(Plain, List, Rest), Call), Calls = in(Home, [Call])
    ;   special(Goal, Calls), !
    ).
calls(when, when(Condition, Goal), _, _, Calls) :- !,
    ( var(Condition) -> Calls = what(Condition) ; Calls = [Goal] ).
calls(prolog_debug, debug(_, Format, Arguments), _, _, [format(Format, Arguments)]) :- !.
calls(yall, Call, _, _, Calls) :-
    Call =.. [Operator, Left, Body|Arguments], memberchk(Operator, [>>, /]), !,
    Lambda =.. [Operator, Left, Body],
    ( lambda_calls(Lambda, Arguments, Goal) -> Calls = [Goal] ; Calls = what(Lambda) ).
calls(Owner, Goal, _, _, Calls) :- safe_meta(Owner:Goal, Calls), !.
calls(system, Goal, _, _, Calls) :- safe_meta(Goal, Calls), !.
calls(Owner, Goal, Module, _, Calls) :- safe_meta(Owner:Goal, Module, Calls), !.
calls(system, Goal, Module, _, Calls) :- safe_meta(Goal, Module, Calls).

/* The arguments that are goals, as meta_predicate/1 declares them. */
declared(Goal, Calls) :-
    (   predicate_property(Goal, meta_predicate(Kinds))
    ->  Goal = _:Plain, Plain =.. [_|Arguments], Kinds =.. [_|Kinds1],
        findall(Call, among(Arguments, Kinds1, Call), Calls)
    ;   Calls = []
    ).
among([X|_], [Kind|_], Call) :- asks(Kind, X, Call).
among([_|Xs], [_|Kinds], Call) :- among(Xs, Kinds, Call).
asks(^, X, Goal) :- !, unquantified(X, Goal).
asks(//, X, call_dcg(X, _, _)) :- !.
asks(0, X, X) :- !.
asks(N, X, Call) :- integer(N), length(More, N), extended(X, More, Call).
unquantified(Goal0, Goal) :-
    (   nonvar(Goal0), Goal0 = _^Goal1 -> unquantified(Goal1, Goal)
    ;   nonvar(Goal0), Goal0 = Module:Goal1, nonvar(Goal1), Goal1 = _^_
    ->  Goal = Module:Goal2, unquantified(Goal1, Goal2)
    ;   Goal = Goal0
    ).

/* A closure is checked for all values of the arguments that it lacks. */
extended(Goal, Arguments, _) :- ( var(Goal) ; \+ is_list(Arguments) ), !, instantiation_error(Goal).
extended(Module:Goal, Arguments, Module:Call) :- !, extended(Goal, Arguments, Call).
extended(Goal, Arguments, Call) :-
    ( callable(Goal) -> true ; type_error(callable, Goal) ),
    Goal =.. [Name|Front], append(Front, Arguments, All), Call =.. [Name|All].

/* Built-ins that depend on what they are given. */
special(apply(Goal, Arguments), [Call]) :-
    ( is_list(Arguments) -> true ; instantiation_error(Arguments) ),
    length(Arguments, N), length(More, N), extended(Goal, More, Call).
special(format(Format), [format(Format, [])]).
special(format(Format, Arguments), Calls) :-
    ( ground(Format) -> true ; instantiation_error(Format) ),
    format_types(Format, Types),
    ( is_list(Arguments) -> List = Arguments ; var(Arguments) -> List = _ ; List = [Arguments] ),
    formats(Types, List, Calls).
special(format(Output, Format, Arguments), Calls) :- into(Output, [format(Format, Arguments)], Calls).
special(format_time(Output, _, _), Calls) :- into(Output, [], Calls).
special(format_time(Output, _, _, _), Calls) :- into(Output, [], Calls).
special(normalize_space(Output, _), Calls) :- into(Output, [], Calls).
special(with_output_to(Output, Goal), Calls) :- into(Output, [Goal], Calls).
special(with_output_to(Output, Goal, _), Calls) :- into(Output, [Goal], Calls).
special(write_term(_, Options), Calls) :- writing(Options, Calls).
special(term_string(_, _, Options), Calls) :- writing(Options, Calls).
special(print_message(_, Message), Calls) :-
    ( var(Message) -> instantiation_error(Message) ; true ),
    findall(Term, ( sub_term(Term, Message), nonvar(Term), Term = format(_, _) ), Calls).
special(message_to_string(Message, _), Calls) :- special(print_message(_, Message), Calls).
special('.'(Dict, Function, Value), Calls) :- function(Function, Dict, Value, Calls).
% variables and flags that somebody has declared to be harmless
special(b_setval(Name, _), Calls) :- variable(Name, Calls).
special(nb_setval(Name, _), Calls) :- variable(Name, Calls).
special(nb_linkval(Name, _), Calls) :- variable(Name, Calls).
special(set_prolog_flag(Flag, Value), Calls) :- ( flag(Flag, Value) -> Calls = [] ; Calls = no ).
% a value for the hooks of a module
special(put_attr(_, Module, Value), Calls) :-
    (   ( var(Module) ; \+ atom(Module) ) -> Calls = what(Module)
    ;   \+ current_module(Module) -> Calls = no
    ;   findall(Hook, ( hook(Hook, Value), predicate_property(Module:Hook, defined) ), Hooks),
        ( Hooks = [attr_unify_hook(_, _)|_] -> Calls = in(Module, Hooks) ; Calls = no )
    ).
special(thread_property(Thread, _), Calls) :- thread(Thread, Calls).
special(thread_statistics(Thread, _, _), Calls) :- thread(Thread, Calls).
% libraries, by their names only
special(use_module(File), Calls) :- library(File, Calls).
special(use_module(File, _), Calls) :- library(File, Calls).
special(ensure_loaded(File), Calls) :- library(File, Calls).
special(load_files(File), Calls) :- library(File, Calls).
special(load_files(File, Options), Calls) :-
    (   var(Options) -> Calls = what(Options)
    ;   ( Options == [] ; Options == [if(not_loaded)] ) -> library(File, Calls)
    ;   Calls = no
    ).

hook(attr_unify_hook(Value, _), Value).
hook(attribute_goals(_, _, _), _).
hook(project_attributes(_, _), _).
hook(attr_portray_hook(Value, _), Value).

grammar(phrase(Body, List), Body, List, []).
grammar(phrase(Body, List, Rest), Body, List, Rest).
grammar(call_dcg(Body, List, Rest), Body, List, Rest).

/* The program can change its own facts. It adds neither a clause with a body, nor one for
 * another module, nor one that would tell the system what to do. */
database(assert(Fact), Fact, fact).
database(asserta(Fact), Fact, fact).
database(assertz(Fact), Fact, fact).
database(retract(Fact), Fact, fact).
database(retractall(Fact), Fact, fact).
database(clause(Head, _), Head, name).
database(current_predicate(Name), Name, name).
about(fact, Fact, Module, Calls) :-
    (   nonvar(Fact), Fact \= _:_, Fact \= (_:-_), Fact \= (_=>_), \+ asked_by_system(Fact, Module)
    ->  Calls = []
    ;   Calls = no
    ).
about(name, Name, _, Calls) :- ( nonvar(Name), Name = _:_ -> Calls = no ; Calls = [] ).
about(known, Head, _, Calls) :- ( nonvar(Head), Head \= _:_ -> Calls = [] ; Calls = no ).
asked_by_system(Head, user) :-
    functor(Head, Name, Arity),
    memberchk(Name/Arity, [
        term_expansion/2, term_expansion/4, goal_expansion/2, goal_expansion/4, portray/1,
        message_hook/3, thread_message_hook/3, message_property/2, prolog_load_file/2,
        prolog_list_goal/1, prolog_exception_hook/4, prolog_exception_hook/5, prolog_event_hook/1,
        prolog_clause_name/2, exception/3, expand_query/4, expand_answer/2, resource/2, resource/3,
        prolog_file_type/2, library_directory/1, file_search_path/2
    ]).

formats([], _, []).
formats([Type|Types], List, Calls) :-
    ( nonvar(List), List = [X|Rest] -> true ; true ),
    (   Type == callable -> Calls = [X|More]
    ;   Type == list -> writing(X, Before), append(Before, More, Calls)
    ;   Calls = More
    ),
    formats(Types, Rest, More).

writing(Options, Calls) :-
    ( is_list(Options) -> true ; instantiation_error(Options) ),
    ( member(Option, Options), var(Option) -> instantiation_error(Option) ; true ),
    findall(call(Goal, _, _), member(portray_goal(Goal), Options), Calls).

into(Output, Calls0, Calls) :-
    (   var(Output) -> Calls = what(Output)
    ;   ( text(Output) ; safe_output(Output) ) -> Calls = Calls0
    ;   Calls = no
    ).
text(current_output).
text(atom(_)).
text(string(_)).
text(codes(_)).
text(codes(_, _)).
text(chars(_)).
text(chars(_, _)).

variable(Name, Calls) :-
    ( var(Name) -> Calls = what(Name) ; safe_global_variable(Name) -> Calls = [] ; Calls = no ).
flag(Flag, Value) :-
    atom(Flag),
    (   memberchk(Flag, [
            back_quotes, double_quotes, float_overflow, float_rounding, float_undefined, float_underflow,
            float_zero_div, generate_debug_info, max_answers_for_subgoal,
            max_answers_for_subgoal_action, max_rational_size, max_rational_size_action,
            max_table_answer_size, max_table_answer_size_action, max_table_subgoal_size,
            max_table_subgoal_size_action, occurs_check, optimise, prefer_rationals,
            rational_syntax, var_prefix, write_attributes
        ]) -> true
    ;   safe_prolog_flag(Flag) -> true
    ;   safe_prolog_flag(Flag, Value)
    ).
thread(Thread, Calls) :-
    ( var(Thread) -> Calls = what(Thread) ; is_thread(Thread) -> Calls = [] ; Calls = no ).

library(File, Calls) :-
    (   var(File) -> Calls = what(File)
    ;   File = library(Path), ground(Path), \+ ( sub_term(Name, Path), leaves(Name) ) -> Calls = []
    ;   Calls = no
    ).
leaves(Name) :- atomic(Name), split_string(Name, "/", "", Parts), memberchk("..", Parts).

/* A key, or a function that every dict has; any other belongs to the module that the tag
 * of the dict names. */
function(Function, _, _, _) :- var(Function), !, instantiation_error(Function).
function(Key, _, _, []) :- atomic(Key), !.
function(Function, _, _, []) :-
    memberchk(Function, [get(_), get(_, _), put(_), put(_, _)]), !.
function(Function, Dict, Value, in(Tag, [Goal])) :-
    (   is_dict(Dict, Tag), atom(Tag) -> extended(Function, [Dict, Value], Goal)
    ;   instantiation_error(Dict)
    ).

/* A declaration that cannot be right is told where it is made. */
:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion(sandbox:safe_primitive(Goal), _) :- sandbox:misplaced(Goal), !, fail.
misplaced(Goal) :-
    (   ( var(Goal) ; Goal = Module:Inner, ( var(Module) ; var(Inner) ) )
    ->  instantiation_error(Goal)
    ;   strip_module(system:Goal, Home, Plain),
        ( callable(Plain) -> true ; type_error(callable, Plain) ),
        (   predicate_property(Home:Plain, defined),
            \+ predicate_property(Home:Plain, imported_from(_)),
            \+ takes_goals(Home:Plain)
        ->  fail
        ;   permission_error(declare, safe_goal, Goal)
        )
    ).
takes_goals(Goal) :-
    predicate_property(Goal, meta_predicate(Kinds)),
    arg(_, Kinds, Kind),
    ( integer(Kind) ; memberchk(Kind, [^, //, :]) ), !.

/* How somebody comes to such a goal. */
:- multifile prolog:message//1.
prolog:message(error(instantiation_error, sandbox(_, Path))) -->
    [ 'Sandbox restriction!'-[], nl, 'Could not derive which predicate may be called from'-[] ],
    callers(Path).
:- multifile prolog:message_context//1.
prolog:message_context(sandbox(_, Path)) -->
    (   { Path == [] } -> [] ; [ nl, 'Reachable from:'-[] ], callers(Path)   ).
callers([]) --> [].
callers([Goal|Goals]) -->
    { copy_term(Goal, Shown), numbervars(Shown, 0, _) },
    [ nl, '\t  ~p'-[Shown] ],
    callers(Goals).
