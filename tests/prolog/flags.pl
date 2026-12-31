% Prolog flags: the values that they take, and flags that are set for a while.
:- use_module(laws).
:- discontiguous law/3.

:- create_prolog_flag(flags_own, 1, []).
:- create_prolog_flag(flags_fixed, 1, [access(read_only)]).
:- create_prolog_flag(flags_choice, n, [type(oneof([n,y]))]).

law(('$current_prolog_flag'(flags_choice, V, Scope, A, T), var(Scope)),
    V-A-T, [n-write-oneof([n,y])]).
law('$current_prolog_flag'(flags_fixed, _, _, write, _), x, []).
law(( findall(N-S-V-A-T, ('$current_prolog_flag'(N,V,S,A,T),
                            memberchk(N, [flags_choice,flags_fixed])), L), msort(L, R) ), R,
    [[flags_choice-global-n-write-oneof([n,y]),flags_fixed-global-1-read-integer]]).
law(( set_prolog_flag(flags_preset, wrong),
      setup_call_cleanup(asserta((user:thread_message_hook(E,warning,_) :-
                         E = prolog_flag_invalid_preset(flags_preset,_,_,_), nb_setval(seen_flag,E)), Ref),
                         create_prolog_flag(flags_preset, 3, [type(integer), keep(true)]), erase(Ref)),
      nb_getval(seen_flag, Message), current_prolog_flag(flags_preset, Value) ), Message-Value,
    [prolog_flag_invalid_preset(flags_preset,wrong,integer,3)-3]).

value(Flag, Value) :- current_prolog_flag(Flag, Value).

law((push_prolog_flag(occurs_check, true), value(occurs_check, V1), pop_prolog_flag(occurs_check), value(occurs_check, V2)),
    V1-V2, [true-false]).
law((push_prolog_flag(flags_own, 2), push_prolog_flag(flags_own, 3), value(flags_own, V1), pop_prolog_flag(flags_own),
     value(flags_own, V2), pop_prolog_flag(flags_own), value(flags_own, V3)), [V1,V2,V3], [[3,2,1]]).
law((push_prolog_flag(occurs_check, true), set_prolog_flag(occurs_check, error), pop_prolog_flag(occurs_check),
     value(occurs_check, V)), V, [false]).
law((push_prolog_flag(occurs_check, true), push_prolog_flag(flags_own, 5), pop_prolog_flag(occurs_check),
     value(flags_own, V1), pop_prolog_flag(flags_own), value(flags_own, V2)), V1-V2, [5-1]).
law((push_prolog_flag(occurs_check, true), ( X = f(X) -> R = yes ; R = no ), pop_prolog_flag(occurs_check)), R, [no]).
law(pop_prolog_flag(flags_own), x, raises(existence_error(pushed_flag, flags_own))).
law(push_prolog_flag(occurs_check, foo), x, raises(domain_error(occurs_check, foo))).
law((catch(push_prolog_flag(occurs_check, foo), _, true), pop_prolog_flag(occurs_check)), x,
    raises(existence_error(pushed_flag, occurs_check))).
law(push_prolog_flag(flags_fixed, 2), x, raises(permission_error(modify, flag, flags_fixed))).
law(push_prolog_flag(_, 2), x, raises(instantiation_error)).
law(push_prolog_flag(occurs_check, _), x, raises(instantiation_error)).
law(push_prolog_flag(1, 2), x, raises(type_error(atom, 1))).
law(pop_prolog_flag(_), x, raises(instantiation_error)).
law(pop_prolog_flag(1), x, raises(type_error(atom, 1))).

% In a file.
:- push_prolog_flag(double_quotes, atom).
as_atom("text").
:- pop_prolog_flag(double_quotes).
as_string("text").
law((as_atom(X), as_string(Y)), X-Y, [text-"text"]).

% The first value of a flag of the program's own gives its type.
given(1).
given(1.5).
given(1r3).
given(a).
given(true).
given(on).
given("s").
given(f(x)).
given([]).
given([a]).
given(_).
takes(First, Options, Value, R) :-
    gensym(flags_new, Flag),
    catch(( create_prolog_flag(Flag, First, Options), set_prolog_flag(Flag, Value),
            current_prolog_flag(Flag, R) ), error(E, _), R = E).
law((given(F), F \== 1r3, findall(R, ( given(V), takes(F, [], V, R) ), L)), F-L,
    [1-[1, type_error(integer, 1.5), type_error(integer, 1r3), type_error(integer, a),
     type_error(integer, true), type_error(integer, on), type_error(integer, "s"),
     type_error(integer, f(x)), type_error(integer, []), type_error(integer, [a]), instantiation_error],
     1.5-[1.0, 1.5, 0.3333333333333333, type_error(float, a), type_error(float, true),
     type_error(float, on), type_error(float, "s"), type_error(float, f(x)), type_error(float, []),
     type_error(float, [a]), instantiation_error], a-[type_error(atom, 1), type_error(atom, 1.5),
     type_error(atom, 1r3), a, true, on, type_error(atom, "s"), type_error(atom, f(x)), [],
     type_error(atom, [a]), instantiation_error], true-[true, type_error(bool, 1.5),
     type_error(bool, 1r3), type_error(bool, a), true, true, type_error(bool, "s"),
     type_error(bool, f(x)), type_error(bool, []), type_error(bool, [a]), instantiation_error],
     on-[true, type_error(bool, 1.5), type_error(bool, 1r3), type_error(bool, a), true, true,
     type_error(bool, "s"), type_error(bool, f(x)), type_error(bool, []), type_error(bool, [a]),
     instantiation_error], "s"-[1, 1.5, 1r3, a, true, on, "s", f(x), [], [a], _],
     f(x)-[1, 1.5, 1r3, a, true, on, "s", f(x), [], [a], _], []-[type_error(atom, 1),
     type_error(atom, 1.5), type_error(atom, 1r3), a, true, on, type_error(atom, "s"),
     type_error(atom, f(x)), [], type_error(atom, [a]), instantiation_error],
     [a]-[1, 1.5, 1r3, a, true, on, "s", f(x), [], [a], _], _-[instantiation_error, instantiation_error,
     instantiation_error, instantiation_error, instantiation_error, instantiation_error,
     instantiation_error, instantiation_error, instantiation_error, instantiation_error,
     instantiation_error]]).
law((member(T, [boolean, atom, integer, float, term]),
     findall(R, ( given(V), takes(V, [type(T)], V, R) ), L)), T-L,
    [boolean-[true, type_error(bool, 1.5), type_error(bool, 1r3), type_error(bool, a), true, true,
     type_error(bool, "s"), type_error(bool, f(x)), type_error(bool, []), type_error(bool, [a]),
     instantiation_error], atom-[type_error(atom, 1), type_error(atom, 1.5), type_error(atom, 1r3), a,
     true, on, type_error(atom, "s"), type_error(atom, f(x)), [], type_error(atom, [a]),
     instantiation_error], integer-[1, type_error(integer, 1.5), type_error(integer, 1r3),
     type_error(integer, a), type_error(integer, true), type_error(integer, on),
     type_error(integer, "s"), type_error(integer, f(x)), type_error(integer, []),
     type_error(integer, [a]), instantiation_error], float-[1.0, 1.5, 0.3333333333333333,
     type_error(float, a), type_error(float, true), type_error(float, on), type_error(float, "s"),
     type_error(float, f(x)), type_error(float, []), type_error(float, [a]), instantiation_error],
     term-[1, 1.5, 1r3, a, true, on, "s", f(x), [], [a], instantiation_error]]).
law((member(O, [type(nosuch), type(_), access(nosuch), access(read_only), access(read_write),
     keep(true), foo(1), foo, _]), takes(1, [O], 2, R)), O-R,
    [type(nosuch)-domain_error(prolog_flag_type, nosuch), type(_)-instantiation_error,
     access(nosuch)-domain_error(prolog_flag_access, nosuch),
     access(read_only)-permission_error(modify, flag, flags_new169), access(read_write)-2, keep(true)-2,
     foo(1)-2, foo-2, _-instantiation_error]).
law(create_prolog_flag(flags_new, 1, foo), x, raises(type_error(list, foo))).
law((create_prolog_flag(flags_kept, 1, []), create_prolog_flag(flags_kept, 2, [keep(true)]),
     value(flags_kept, V)), V, [1]).
law((create_prolog_flag(flags_kept, 1, []), create_prolog_flag(flags_kept, a, []),
     value(flags_kept, V)), V, raises(type_error(integer, a))).
law((member(G, [create_prolog_flag(_, 1, []), create_prolog_flag(1, 1, []),
     create_prolog_flag(f(x), 1, []), create_prolog_flag("f", 1, []), set_prolog_flag(_, 1),
     set_prolog_flag(1, 1), set_prolog_flag("double_quotes", codes), current_prolog_flag(1, _),
     current_prolog_flag("bounded", _), current_prolog_flag(flags_nosuch, _),
     set_prolog_flag(flags_unheard_of, 1)]), catch(( G -> R = yes ; R = no ), error(R, _), true)), G-R,
    [create_prolog_flag(_, 1, [])-instantiation_error, create_prolog_flag(1, 1, [])-type_error(atom, 1),
     create_prolog_flag(f(x), 1, [])-type_error(atom, f(x)),
     create_prolog_flag("f", 1, [])-type_error(atom, "f"), set_prolog_flag(_, 1)-instantiation_error,
     set_prolog_flag(1, 1)-type_error(atom, 1),
     set_prolog_flag("double_quotes", codes)-type_error(atom, "double_quotes"),
     current_prolog_flag(1, _)-type_error(atom, 1),
     current_prolog_flag("bounded", _)-type_error(atom, "bounded"),
     current_prolog_flag(flags_nosuch, _)-no, set_prolog_flag(flags_unheard_of, 1)-yes]).

% The flags of the system take the values that they have a meaning for.
taken(Flag, Value, R) :-
    ( current_prolog_flag(Flag, Old) -> true ; Old = none ),
    catch(( set_prolog_flag(Flag, Value), R = yes ), error(R, _), true),
    ( R == yes, Old \== none -> set_prolog_flag(Flag, Old) ; true ).
law((member(F-V, [double_quotes-foo, double_quotes-1, back_quotes-string, unknown-foo, occurs_check-foo,
     character_escapes-foo, fileerrors-x, gc-x, last_call_optimisation-x, encoding-foo, encoding-1,
     prefer_rationals-x, iso-x, float_overflow-foo, float_zero_div-foo, float_undefined-foo,
     float_rounding-foo, max_tagged_integer-1, bounded-true, version-1, arch-x, pid-1, max_arity-5,
     argv-[a|b], argv-a, os_argv-a, toplevel_prompt-1, toplevel_mode-x, toplevel_var_size-a,
     toplevel_print_anon-x, prompt_alternatives_on-x, debug_on_error-x, report_error-x, editor-1,
     theme-x, tmp_dir-1, answer_format-1, history-a, verbose-x, verbose_load-x, verbose_autoload-x,
     traditional-true, generate_debug_info-x, optimise-x, warn_override_implicit_import-x,
     stream_type_check-x, colon_sets_calling_context-false, source_search_working_directory-1,
     dialect-foo, autoload-x, home-1, determinism_error-x, history-1]), taken(F, V, R)), F-V-R,
    [double_quotes-foo-domain_error(double_quotes, foo), double_quotes-1-type_error(atom, 1),
     back_quotes-string-yes, unknown-foo-domain_error(unknown, foo),
     occurs_check-foo-domain_error(occurs_check, foo), character_escapes-foo-type_error(bool, foo),
     fileerrors-x-type_error(bool, x), gc-x-type_error(bool, x),
     last_call_optimisation-x-type_error(bool, x), encoding-foo-domain_error(encoding, foo),
     encoding-1-type_error(atom, 1), prefer_rationals-x-type_error(bool, x), iso-x-type_error(bool, x),
     float_overflow-foo-domain_error(flag_value, foo), float_zero_div-foo-domain_error(flag_value, foo),
     float_undefined-foo-domain_error(flag_value, foo),
     float_rounding-foo-domain_error(flag_value, foo),
     max_tagged_integer-1-permission_error(modify, flag, max_tagged_integer),
     bounded-true-permission_error(modify, flag, bounded),
     version-1-permission_error(modify, flag, version), arch-x-permission_error(modify, flag, arch),
     pid-1-permission_error(modify, flag, pid), max_arity-5-permission_error(modify, flag, max_arity),
     argv-[a|b]-yes, argv-a-yes, os_argv-a-yes, toplevel_prompt-1-type_error(atom, 1),
     toplevel_mode-x-yes, toplevel_var_size-a-type_error(integer, a),
     toplevel_print_anon-x-type_error(bool, x), prompt_alternatives_on-x-yes,
     debug_on_error-x-type_error(bool, x), report_error-x-type_error(bool, x),
     editor-1-type_error(atom, 1), theme-x-yes, tmp_dir-1-type_error(atom, 1), answer_format-1-yes,
     history-a-yes, verbose-x-yes, verbose_load-x-yes, verbose_autoload-x-type_error(bool, x),
     traditional-true-permission_error(modify, flag, traditional),
     generate_debug_info-x-type_error(bool, x), optimise-x-type_error(bool, x),
     warn_override_implicit_import-x-type_error(bool, x),
     stream_type_check-x-domain_error(stream_type_check, x),
     colon_sets_calling_context-false-permission_error(modify, flag, colon_sets_calling_context),
     source_search_working_directory-1-yes, dialect-foo-permission_error(modify, flag, dialect),
     autoload-x-domain_error(autoload, x), home-1-permission_error(modify, flag, home),
     determinism_error-x-yes, history-1-type_error(atom, 1)]).
law((member(F-V, [double_quotes-atom, back_quotes-symbol_char, unknown-error, occurs_check-error,
     gc-false, prefer_rationals-true, float_overflow-infinity, float_rounding-to_zero, argv-[],
     argv-[a, b], toplevel_mode-recursive, prompt_alternatives_on-groundness, toplevel_var_size-0,
     access_level-system, tmp_dir-'/tmp', color_term-false, determinism_error-silent,
     stream_type_check-true, write_attributes-portray, answer_write_options-[max_depth(3)],
     debug_on_error-false, editor-vi, verbose-silent, optimise-true]), taken(F, V, R)), F-V-R,
    [double_quotes-atom-yes, back_quotes-symbol_char-yes, unknown-error-yes, occurs_check-error-yes,
     gc-false-yes, prefer_rationals-true-yes, float_overflow-infinity-yes, float_rounding-to_zero-yes,
     argv-[]-yes, argv-[a, b]-yes, toplevel_mode-recursive-yes, prompt_alternatives_on-groundness-yes,
     toplevel_var_size-0-yes, access_level-system-yes, tmp_dir-'/tmp'-yes, color_term-false-yes,
     determinism_error-silent-yes, stream_type_check-true-yes, write_attributes-portray-yes,
     answer_write_options-[max_depth(3)]-yes, debug_on_error-false-yes, editor-vi-yes,
     verbose-silent-yes, optimise-true-yes]).

% The terms and goals of a query have a limit, and a program can go on after it was reached.
endless(N, S) :- M is N+1, endless(M, T), S is T+1.
grows(L) :- grows([x|L]).
limited(Goal, E) :-
    limited(10000000, Goal, E).
limited(Bytes, Goal, E) :-
    current_prolog_flag(stack_limit, Before),
    setup_call_cleanup(set_prolog_flag(stack_limit, Bytes), catch(Goal, error(E, _), true),
                       set_prolog_flag(stack_limit, Before)).
law(current_prolog_flag(stack_limit, L), L, [1073741824]).
law(( member(G, [endless(1, _), grows([]), endless(1, _)]), limited(G, E) ), E,
    [resource_error(stack), resource_error(stack), resource_error(stack)]).
law(( limited(numlist(1, 5000, L), _), length(L, N) ), N, [5000]).
% A single constructor can exceed the available space before the
% next recursive goal. Neither the partial list nor the text escapes.
law(( limited(1000000, length(L, 10000000), E), var(L), length([a,b], N) ),
    E-N, [resource_error(stack)-2]).
law(( limited(1000000, format(string(S), "~txx~1000000|", []), E), var(S),
      limited(1000000, format(string(T), "~tOK~5|", []), _),
      limited(1000000, format(string(U), "~1000000c", [0'a]), F), var(U) ),
    E-T-F, [resource_error(stack)-"   OK"-resource_error(stack)]).
law(( limited(1000000,
              (between(1,20,I), trim_stacks, N is 1<<I, length(X,N), numbervars(X,0,_), fail),
              E), var(X) ), E, [resource_error(stack)]).

% A generator may keep answering without another recursive call. An overflow
% drops its partial result, runs cleanup once and leaves the caller usable.
:- dynamic cleaned/0.
law(( retractall(cleaned),
      limited(1000000, call_cleanup(findall(t(I), between(1,50000,I), L), assertz(cleaned)), E),
      var(L), findall(ok, cleaned, Seen), findall(J, between(1,3,J), Small) ),
    E-Seen-Small, [resource_error(stack)-[ok]-[1,2,3]]).
law(( limited(1000000, findall(L, (between(1,3000,_), findall(Y,between(1,100,Y),L)), All), E),
      var(All) ), E, [resource_error(stack)]).
law(( limited(1000000, aggregate_all(count, between(1,500000,_), N), E), var(E) ),
    N, [500000]).
law(( member(V, [foo, 1000, -5]), catch(set_prolog_flag(stack_limit, V), error(E, _), true) ), E,
    [type_error(integer, foo), permission_error(limit, stacks, 1000), domain_error(not_less_than_zero, -5)]).
law(( current_prolog_flag(stack_limit, Old), set_prolog_flag(stack_limit, 1180591620717411303424),
      current_prolog_flag(stack_limit, New), set_prolog_flag(stack_limit, Old), New > Old ), x, [x]).
law(( member(F, [qcompile, agc_margin, table_space, shared_table_space, epilog, trace_gc, packs, xdg, debugger_show_context]),
      current_prolog_flag(F, V) ), F-V,
    [qcompile-false, agc_margin-10000, table_space-1073741824, shared_table_space-1073741824, epilog-false, trace_gc-false,
     packs-true, xdg-true, debugger_show_context-false]).
law(( current_prolog_flag(qcompile, V), set_prolog_flag(qcompile, auto), current_prolog_flag(qcompile, W), set_prolog_flag(qcompile, V) ),
    W, [auto]).

under_limit(Bytes, Goal) :-
    setup_call_cleanup(set_prolog_flag(max_integer_size, Bytes), call(Goal),
                       set_prolog_flag(max_integer_size, infinite)).
law(( under_limit(10, current_prolog_flag(max_integer_size, N)),
      \+ current_prolog_flag(max_integer_size, _) ), N, [1000]).
law(under_limit(1200, '$current_prolog_flag'(max_integer_size, N, _, Access, Type)),
    N-Access-Type, [1200-write-integer]).
law(( create_prolog_flag(max_integer_size, 500, []), current_prolog_flag(max_integer_size,N),
      set_prolog_flag(max_integer_size, infinite) ), N, [1000]).
law(set_prolog_flag(max_integer_size,-1), x, raises(domain_error(not_less_than_zero,-1))).
law(set_prolog_flag(max_integer_size,none), x, raises(type_error(integer,none))).
law(set_prolog_flag(max_integer_size,_), x, raises(instantiation_error)).
law(under_limit(1000, (X is (1<<6000)>>6000, Y is 0<<10000)), X-Y, [1-0]).
law(under_limit(1000, _ is (1<<10000)+1), x, raises(resource_error(tripwire(max_integer_size,1000)))).
law(under_limit(1000, _ is 3^10000), x, raises(resource_error(tripwire(max_integer_size,1000)))).
law(under_limit(1000, _ is (2^5000)*(2^5000)), x,
    raises(resource_error(tripwire(max_integer_size,1000)))).
law(under_limit(1000, _ is 1 rdiv (1<<10000)), x,
    raises(resource_error(tripwire(max_integer_size,1000)))).
law(( X is 1<<10000, under_limit(1000, _ is X+1) ), x,
    raises(resource_error(tripwire(max_integer_size,1000)))).
law(( \+ current_prolog_flag(max_integer_size,_), A is 1<<10000, X is msb(A) ), X, [10000]).

:- initialization(( check_laws(flags), halt )).
