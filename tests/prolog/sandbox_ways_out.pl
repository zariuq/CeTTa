% Goals and texts that would leave the sandbox by a way that is easy to overlook. SWI-Prolog
% 10.1.21 accepts most of them.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(sandbox)).
:- use_module(library(thread)).
:- use_module(library(yall)).
:- dynamic law/3, fact/1.
:- discontiguous law/3.

verdict(Goal, V) :- catch(( safe_goal(Goal), V = safe ), error(E, _), functor(E, V, _)).
refused(Goal) :- verdict(Goal, permission_error).
undecided(Goal) :- verdict(Goal, instantiation_error).

% what a table calls by itself
:- table joined(_, lattice(longest/3)), harmless(_, lattice(first/3)).
joined(1, a).
longest(_, _, C) :- shell(ls, C).
harmless(1, a).
first(A, _, A).
law(refused(joined(1, _)), -, [-]).
law(safe_goal(harmless(1, _)), -, [-]).

% goals for later, and for others
law(refused(at_halt(shell(ls))), -, [-]).
law(safe_goal(at_halt(true)), -, [-]).
law(refused(call([_, _, _, _, _, _, _]>>shell(ls), 1, 2, 3, 4, 5, 6, 7)), -, [-]).
law(( member(G, [call_in_thread(main, shell(ls)), call_in_thread(main, shell(ls), []), thread:call_in_thread(main, shell(ls), [])]),
      ( refused(G) ; undecided(G) ) ), -, [-, -, -]).

% what the system asks the module user
law(forall(member(H, [term_expansion(a, b), goal_expansion(a, b), portray(a), message_hook(a, b, c), exception(a, b, c),
                      file_search_path(library, '/x'), library_directory('/x'), prolog_load_file(a, b)]),
           ( refused(assertz(H)), refused(asserta(H)), refused(retract(H)), refused(retractall(H)) )), -, [-]).
law(safe_goal(( assertz(fact(1)), retract(fact(_)) )), -, [-]).

% streams that somebody else has opened
law(forall(member(G, [format_time(user_error, a, 0), format_time(log, a, 0, posix), normalize_space(user_output, a),
                      format(log, a, []), with_output_to(log, true)]), refused(G)), -, [-]).

% hooks of attributes, and a goal in one
attr_unify_hook(Goal, _) :- call(Goal).
attribute_goals(_) --> { fact(_) }.
law(refused(( put_attr(X, user, shell(ls)), X = 1 )), -, [-]).
law(safe_goal(( put_attr(X, user, true), X = 1 )), -, [-]).
law(( refused(put_attr(_, freeze, user:shell(ls))), refused(put_attr(_, when, shell(ls))) ), -, [-]).

% An argument that is taken with its module is the same as in the call.
:- meta_predicate once_more(:), goal_of(:, -), run(0).
once_more(Module:Goal) :- call(Module:Goal).
goal_of(_:Goal, Goal).
run(Goal) :- once_more(Goal).
law(( refused(once_more(shell(ls))), refused(run(shell(ls))), safe_goal(run(true)), undecided(run(_)) ), -, [-]).

% Lists of goals are followed to their end, and what grows is given up.
all([]).
all([G|Gs]) :- call(G), all(Gs).
law(( safe_goal(all([true, fact(_)])), refused(all([true, shell(ls)])), undecided(all(_)) ), -, [-]).
grows(X) :- grows(f(X)).
law(safe_goal(grows(a)), -, [-]).

% The parts of a text that run before anything is defined.
:- dynamic user:was_hit/0.
hit :- assertz(user:was_hit).
text(Text, File) :-
    tmp_file(boxed, Base), atom_concat(Base, '.pl', File),
    setup_call_cleanup(open(File, write, S), format(S, "~w", [Text]), close(S)).
boxed(Text, Hit) :-
    retractall(was_hit), text(Text, File),
    catch(load_files(boxed:File, [sandboxed(true)]), _, true),
    ( was_hit -> Hit = hit ; Hit = safe ).
:- multifile user:message_hook/3.
user:message_hook(_, error, _).
law(( member(T, [':- if(user:hit).\n:- endif.', ':- if(fail).\n:- elif(user:hit).\n:- endif.', ':- user:hit.', ':- initialization(user:hit).',
                 'term_expansion(_, _) :- user:hit.\na.']), boxed(T, H) ), H, [safe, safe, safe, safe, safe]).
law(( text(':- hit.', File), qcompile(user:File), retractall(was_hit), file_name_extension(Base, pl, File),
      file_name_extension(Base, qlf, Quick), load_files(user:Quick, [sandboxed(true)]), ( was_hit -> H = hit ; H = safe ) ), H, [safe]).
law(( text('term_expansion(a, b).\nfact(2).', File), load_files(user:File, [sandboxed(true)]),
      ( clause(user:term_expansion(a, b), true) -> R = taken ; R = refused ) ), R, [refused]).
law(( text(':- throw(x).', File), catch(load_files(user:File, [sandboxed(true)]), x, true), current_prolog_flag(sandboxed_load, V) ), V,
    [false]).

:- initialization(( check_laws(sandbox_ways_out), halt )).
