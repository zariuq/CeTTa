/* Predicates under the names and with the arguments that they had in older versions of the system. Each
 * says in one line what it is called today. */
:- module(backward_compatibility, [
    '$apropos_match'/2, '$arch'/2, '$argv'/1, '$declare_module'/3, '$home'/1, '$module'/2, '$set_prompt'/1,
    '$sig_atomic'/1, '$strip_module'/3, '$version'/1, 'C'/3, at_initialization/1, call_cleanup/3,
    checklist/2, concat/3, concat_atom/2, concat_atom/3, convert_time/2, convert_time/8, current_module/2,
    current_mutex/3, current_thread/2, displayq/1, displayq/2, eval_license/0, export_list/2, feature/2,
    flush/0, free_variables/2, hash/1, hash_term/2, index/1, lock_predicate/2, merge/3, merge_set/3,
    message_queue_size/2, proper_list/1, read_clause/1, read_clause/2,
    read_history/6, read_pending_input/3, read_variables/2, read_variables/3, set_base_module/1,
    set_feature/2, setup_and_call_cleanup/3, setup_and_call_cleanup/4, sformat/2, sformat/3, string_to_atom/2,
    string_to_list/2, sublist/3, substring/4, sumlist/2, thread_at_exit/1, trie_insert_new/3,
    unlock_predicate/2, write_length/3, write_ln/1]).
:- autoload(library(lists), [sum_list/2]).
:- autoload(library(apply), [maplist/2]).
:- autoload(library(error), [must_be/2]).
:- module_transparent '$strip_module'/3.
:- meta_predicate
    '$sig_atomic'(0), at_initialization(0), call_cleanup(0, ?, 0),
    checklist(1, +), hash(:), index(:), set_base_module(:), setup_and_call_cleanup(0, 0, 0),
    setup_and_call_cleanup(0, 0, ?, 0), sublist(1, +, ?).

sumlist(Xs, Sum) :- sum_list(Xs, Sum).

/* What the program runs on. */
'$arch'(Architecture, unknown) :- current_prolog_flag(arch, Architecture).
'$version'(Version) :- current_prolog_flag(version, Version).
'$home'(Directory) :- current_prolog_flag(home, Directory).
'$argv'(Arguments) :- current_prolog_flag(os_argv, Arguments).
feature(Flag, Value) :- current_prolog_flag(Flag, Value).
set_feature(Flag, Value) :- set_prolog_flag(Flag, Value).
'$set_prompt'(Prompt) :- set_prolog_flag(toplevel_prompt, Prompt).
eval_license :- license.

/* Writing. */
displayq(Term) :- write_term(Term, [quoted(true), ignore_ops(true)]).
displayq(Stream, Term) :- write_term(Stream, Term, [quoted(true), ignore_ops(true)]).
write_ln(Term) :- writeln(Term).
flush :- flush_output.
sformat(String, Format) :- format(string(String), Format, []).
sformat(String, Format, Arguments) :- format(string(String), Format, Arguments).

/* Reading. */
read_clause(Term) :- current_input(In), read_clause(In, Term).
read_clause(Stream, Term) :- read_clause(Stream, Term, []).
read_variables(Term, Bindings) :- read_term(Term, [variable_names(Bindings)]).
read_variables(Stream, Term, Bindings) :- read_term(Stream, Term, [variable_names(Bindings)]).
read_pending_input(Stream, Codes, Tail) :- read_pending_codes(Stream, Codes, Tail).
read_history(Show, Help, Special, Prompt, Term, Bindings) :-
    read_term_with_history(Term,
        [show(Show), help(Help), no_save(Special), prompt(Prompt), variable_names(Bindings)]).

/* Atoms and texts. */
concat(A, B, Atom) :- atom_concat(A, B, Atom).
concat_atom([A, B], Atom) :- !, atom_concat(A, B, Atom).  % also splits the atom
concat_atom(List, Atom) :- atomic_list_concat(List, Atom).
concat_atom(List, Separator, Atom) :- atomic_list_concat(List, Separator, Atom).
'$apropos_match'(Part, Text) :-
    must_be(nonvar, Part), downcase_atom(Text, Small), sub_atom(Small, _, _, _, Part), !.
string_to_list(String, Codes) :- string_codes(String, Codes).
substring(String, First, Length, Part) :-
    Before is First-1, sub_string(String, Before, Length, _, Part).

/* Lists and terms. */
proper_list(List) :- is_list(List).
free_variables(Term, Variables) :- term_variables(Term, Variables).
hash_term(Term, Hash) :- term_hash(Term, Hash).
checklist(Goal, List) :- maplist(Goal, List).
sublist(_, [], []) :- !.
sublist(Goal, [Element|List], Part) :-
    ( call(Goal, Element) -> Part = [Element|Part1] ; Part = Part1 ), sublist(Goal, List, Part1).
'C'([Head|Tail], Head, Tail).

/* merge_set(+As, +Bs, -Set) and merge(+As, +Bs, -List): both are in order. Only merge/3 keeps an element of
 * both twice. */
merge_set([], Set, Set) :- !.
merge_set(Set, [], Set) :- !.
merge_set([A|As], [B|Bs], Set) :- compare(Order, A, B), merge_set(Order, A, As, B, Bs, Set).
merge_set(<, A, As, B, Bs, [A|Set]) :- merge_set(As, [B|Bs], Set).
merge_set(=, A, As, _, Bs, [A|Set]) :- merge_set(As, Bs, Set).
merge_set(>, A, As, B, Bs, [B|Set]) :- merge_set([A|As], Bs, Set).

merge([], List, List) :- !.
merge(List, [], List) :- !.
merge([A|As], [B|Bs], [First|List]) :-
    ( A @=< B -> First = A, merge(As, [B|Bs], List) ; First = B, merge([A|As], Bs, List) ).

/* Modules. */
'$strip_module'(Term, Module, Plain) :- strip_module(Term, Module, Plain).
'$module'(Old, New) :- '$current_typein_module'(Old), '$set_typein_module'(New).
current_module(Module, File) :- module_property(Module, file(File)).
export_list(Module, Exports) :- module_property(Module, exports(Exports)).
set_base_module(Module:Base) :- set_module(Module:base(Base)).

'$declare_module'(Module, File, Line) :- set_module(Module:'$text'(File:Line)).

/* Predicates, by name and arity in the module user. A locked one counts as a part of the system. */
lock_predicate(Name, Arity) :- locked(Name, Arity, true).
unlock_predicate(Name, Arity) :- locked(Name, Arity, false).
locked(Name, Arity, Locked) :-
    ( Name == [] -> true ; must_be(atom, Name) ),
    functor(Head, Name, Arity), '$set_predicate_attribute'(user:Head, system, Locked).

/* Threads, queues and mutexes. A mutex that nobody holds has the owner [] and the count 0. The goals of
 * thread_at_exit/1, a built-in, run when the thread ends. */
current_thread(Thread, Status) :-
    catch(thread_property(Thread, status(Status)), error(existence_error(_, _), _), fail).
message_queue_size(Queue, Size) :- message_queue_property(Queue, size(Size)).
current_mutex(Mutex, Owner, Count) :-
    catch(mutex_property(Mutex, status(Status)), error(existence_error(_, _), _), fail),
    ( Status = locked(Owner0, Count0) -> true ; Owner0 = [], Count0 = 0 ),
    Owner = Owner0, Count = Count0.

/* Goals. */
at_initialization(Goal) :- initialization(Goal, restore).
call_cleanup(Goal, Reason, Cleanup) :- setup_call_catcher_cleanup(true, Goal, Reason, Cleanup).
setup_and_call_cleanup(Setup, Goal, Cleanup) :- setup_call_cleanup(Setup, Goal, Cleanup).
setup_and_call_cleanup(Setup, Goal, Reason, Cleanup) :-
    setup_call_catcher_cleanup(Setup, Goal, Reason, Cleanup).
'$sig_atomic'(Goal) :- sig_atomic(Goal).
trie_insert_new(Trie, Term, Handle) :- trie_insert(Trie, Term, [], Handle).

/* Every predicate is indexed when it is called, so these say nothing any more. */
index(Head) :- print_message(warning, decl_no_effect(index(Head))).
hash(Indicator) :- print_message(warning, decl_no_effect(hash(Indicator))).
:- multifile prolog:message//1.
prolog:message(decl_no_effect(Declaration)) -->
    [ 'Deprecated declaration has no effect: ~p'-[Declaration] ].

/* Times. */
convert_time(Stamp, String) :- format_time(string(String), '%a %b %e %H:%M:%S %Y', Stamp, posix).
convert_time(Stamp, Year, Month, Day, Hour, Minute, Second, Milliseconds) :-
    stamp_date_time(Stamp, date(Year, Month, Day, Hour, Minute, Seconds, _, _, _), local),
    Second is integer(float_integer_part(Seconds)),
    Milliseconds is min(999, round(float_fractional_part(Seconds)*1000)).
