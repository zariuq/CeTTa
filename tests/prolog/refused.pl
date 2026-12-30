% Goals that ask for memory in many places. refusal.c runs each case with
% every one of its requests refused: it succeeds, or raises
% resource_error(memory), and succeeds when it is asked again. The program
% itself says whether the cases hold.
:- use_module(library(lists)).
:- use_module(library(process)).
:- use_module(library(date)).
:- use_module(library(sha)).
:- use_module(library(heaps)).
:- use_module(library(listing)).
:- use_module(library(aggregate)).
:- use_module(library(wfs)).
:- use_module(library(clpfd)).
:- use_module(library(quasi_quotations)).
:- use_module(library(prolog_breakpoints)).
:- use_module(library(dcg/basics), [blanks/2,string_without/4]).
:- multifile user:prolog_trace_interception/4.
:- discontiguous case/1.
:- dynamic((fact/1, fact/2, kept/1, made/1, made/2, gone/1, m1:body/1, loaded/1, text_file/1, promised_file/1, heard/1)).

% a list, a deep term, and one whose parts are shared
items(N, L) :- findall(I, between(1, N, I), L).
deep(0, X, X) :- !.
deep(N, X, T) :- M is N-1, deep(M, f(X, N), T).
shared(0, X, X) :- !.
shared(N, X, T) :- M is N-1, shared(M, h(X, X), T).
% runs without its answers
runs(G) :- \+ \+ G.
clean(P) :- H =.. [P, _], retractall(H).
plain(1).
plain(2).
hears(_).
hears(_, _).

% rules
len([], N) => N = 0.
len([_|T], N) => len(T, M), N is M+1.
twice(X, X) => true.
twice(_, _) => fail.
pick(X, Y), member(Y, [1,2,3]), Y > X => true.
pick(_, Y) => Y = 0.
part(X, Y), X = f(Z, _), Z = f(_, _) => part(Z, Y).
part(X, Y) => Y = X.
case(rule) :- items(12, L), len(L, N), N == 12.
case(rule_shared) :- shared(70, a, S), shared(70, a, T), twice(S, T).
case(rule_guard) :- pick(1, Y), Y == 2, pick(3, Z), Z == 0.
case(rule_pattern) :- deep(8, a, T), part(T, X), X = f(a, _).
case(rule_error) :- catch(len(a, _), error(existence_error(matching_rule, G), _), true), G = len(_, _).
case(rule_added) :-
    retractall(made(_, _)), assertz('?=>'(made(X, Y), (X = f(Z, [a|T]), Y = g(Z), Z > 1, !, T = []))),
    made(f(2, [a|L]), g(2)), L == [].
case(rule_read) :- findall(H-B, ( H = pick(5, _), clause(H, B) ), L), length(L, 2).
case(rule_removed) :- clean(gone), assertz((gone(1) => true)), retract((gone(1) => _)), \+ clause(gone(_), _).
case(rule_listed) :- with_output_to(string(S), listing(part/2)), sub_string(S, _, _, _, "=>").

% calls that can run as compiled functions: on numbers, on lists with parts that they only hand on, and
% one with a result whose parts are shared
sum_to(0, 0) :- !.
sum_to(N, S) :- M is N-1, sum_to(M, T), S is T+N.
joined([], Ys, Ys).
joined([X|Xs], Ys, [X|Zs]) :- joined(Xs, Ys, Zs).
doubled(0, T, T) :- !.
doubled(N, T, R) :- M is N-1, doubled(M, h(T, T), R).
case(called_numbers) :- sum_to(300, S), S == 45150.
case(called_lists) :- items(200, L), joined([_|L], [V, 1.5], R), length(R, 203), last(R, X), X == 1.5, V = 1.
rows_down(0, []) :- !.
rows_down(N, [N|T]) :- M is N-1, rows_down(M, T).
case(called_prefix) :- rows_down(3000, L), length(L, 3000), last(L, 1).
two_rows(0, [], []) :- !.
two_rows(N, [N|As], [N|Bs]) :- M is N-1, two_rows(M, As, Bs).
case(called_pair) :-
    two_rows(1400, As, Bs), length(As,1400), As == Bs, last(Bs,1).
case(selective_copy) :-
    T = box(A), copy_term([X], pair(X,T), [Y], pair(Y,U)),
    X \== Y, same_term(T,U), U = box(B), A == B.
case(called_shared) :- doubled(60, f(_), T), T = h(A, B), same_term(A, B).
% An allocation can fail while planning, while saving a position or
% while building the result. A second call must see the whole input.
read_name(A) --> string_without(" ⟨⟩",Cs), {Cs \= [], atom_codes(A,Cs)}.
read_group(A) --> blanks, "⟨", blanks, read_children(A), blanks, "⟩", blanks, !.
read_group(A) --> blanks, read_name(A), blanks.
read_children([X|Xs]) --> read_group(X), blanks, read_children(Xs).
read_children([]) --> [].
case(called_grammar) :-
    string_codes("⟨λ ⟨one two⟩ ⟨⟩ ∀⟩!",Codes),
    phrase(read_group(A), Codes, R), A == ['λ',[one,two],[],'∀'], R == [33].
case(undo) :-
    retractall(kept(_)),
    ( undo(assertz(kept(first))), undo(assertz(kept(pair(X,X)))), X = late, fail
    ; findall(T, retract(kept(T)), [pair(A,B),first]), var(A), A == B ).
case(undo_exception) :-
    catch((undo(throw(undone(f(_)))), fail), undone(f(X)), var(X)).
case(inferences) :-
    call_with_inference_limit(sum_to(300,_), 50, R), R == inference_limit_exceeded,
    findall(X-D, call_with_inference_limit(between(1,2,X),50,D), [1-true,2-!]).
case(timed) :-
    call_with_time_limit(10, (garbage_collect, between(1,3,X)), context(X)), X == 1.
case(depth) :-
    call_with_depth_limit(sum_to(20,_), 8, depth_limit_exceeded),
    call_with_depth_limit((garbage_collect, sum_to(20,X)), 50, D), X == 210, integer(D).
located(a,1). located(a,2). located(a,3). located(b,1). located(b,2).
located(b,3). located(c,1). located(c,2). located(c,3).
case(paired_keys) :-
    forall(between(1,20,_), once(located(c,3))),
    findall(X, located(X,3), [a,b,c]).

% clauses: nested conjunctions, a body from another module, closed parts
case(body) :-
    retractall(m1:body(_)), assertz((m1:body(X) :- ((atom(X), true), ( true ; fail, true )), \+ fail)),
    clause(m1:body(_), B), B = user:(_, _), m1:body(a).
case(closed) :-
    items(40, L), clean(fact), assertz(fact(L)), runs(fact(_)), fact(M), M == L, clause(fact(K), true), K == L.
case(open) :- items(40, L), retractall(fact(_, _)), assertz(fact(X, [X|L])), fact(1, [Y|_]), Y == 1.
case(control) :-
    G = ( member(X, [1,2,3]), ( X =:= 2 -> true ; fail ) ; X = 4 ), findall(X, G, L), L == [2,4].

% texts
case(codes) :- atom_codes(abc, L), atom_codes(A, L), A == abc, number_codes(N, "12.5"), N =:= 12.5.
case(split) :- split_string("/home//jan///nice/path", "/", " ", L), length(L, 8).
case(joined) :- atomic_list_concat([a,1,"b",2.5], '-', A), atomic_list_concat(L, '-', A), length(L, 4).
case(pieces) :- findall(X, sub_atom(abcde, _, 2, _, X), L), L == [ab,bc,cd,de].
long(S, 0, S) :- !.
long(S0, N, S) :- string_concat(S0, S0, S1), M is N-1, long(S1, M, S).
case(places) :- long("aé", 13, S), string_code(9000, S, C), C == 0'é, sub_string(S, 12000, 2, _, T), T == "aé".
case(cases) :- upcase_atom('straße ü', A), string_upper("ab", S), string_lower(S, T), T == "ab", atom_length(A, 8).
case(read) :- term_to_atom(T, 'f(X,Y,X,"s",[1,2|Z])'), T = f(_,_,_,_,_), term_string(U, "a+b"), U == a+b.
case(written) :- format(string(S), "~w ~q ~a ~d ~2f ~e~t~30|~s", [f(X,Y,X), 'A b', c, 12345, 2.5, 1.0, "xyz"]), string(S), Y = 1.

% terms
case(lists) :- length(L, 20), items(20, M), L = M, msort(M, K), sort(0, @>=, K, [20|_]), length(K, 20).
case(taken_apart) :- items(20, L), T =.. [f|L], functor(T, f, 20), T =.. [_|M], M == L.
case(copied) :- shared(30, X, T), copy_term(T-X, U-Y), Y = 1, term_variables(U, []), T \== U.
case(variable_read) :-
    shared(30,X,T), X = pair(A,B), length(S,28),
    term_variables(view(T,B,S,T),[First,Second|Rest]),
    First == A, Second == B, Rest == S.
case(collection_pages) :-
    length(L,160), L=[A,B|_], T=pair(A,L), U=hold(T,T,B),
    ( A=B, garbage_collect, A==B, fail
    ; garbage_collect, A\==B, U=hold(X,Y,Z), same_term(X,Y), X==pair(A,L), Z==B,
      term_variables(U,Vars), Vars==L ).
case(choice_frame) :-
    prolog_current_choice(Before), between(1,3,X), prolog_current_choice(C),
    prolog_choice_attribute(C,frame,F), garbage_collect,
    prolog_choice_attribute(C,frame,F), prolog_frame_attribute(F,argument(3),Y),
    X == Y, X == 1, prolog_cut_to(Before),
    catch((prolog_frame_attribute(F,goal,_),fail),error(type_error(frame_reference,F),_),true).
case(waiting) :- freeze(X, true), when(ground(Y-X), Z = 1), copy_term(X-Y, C, Gs), C = _-_, Gs = [_|_], X = 1, Y = 2, Z == 1.
case(offers) :-
    retractall(fact(_,_)), assertz(fact(_, wild)),
    forall(between(1,8,I),assertz(fact(slot(I),I))), asserta(fact(slot(4),before)),
    findall(V,fact(slot(4),V),[before,wild,4]), findall(K,fact(K,4),[slot(4)]).
case(numbered) :- deep(6, _, T), numbervars(T, 0, 1), term_to_atom(T, A), atom(A).
case(cells) :- deep(20, X, T), term_size(T, N), N > 0, term_singletons(T, [Y]), X == Y, term_hash(a(b), H), integer(H).
case(sorted) :- keysort([c-1,a-2,b-3,a-4], L), L = [a-2,a-4,b-3,c-1], predsort([O,A,B]>>compare(O,A,B), [c,b,a,b], [a,b,c]).
case(grouped) :- setof(X-Y, member(X-Y, [2-a,1-b,2-a,1-a]), L), L == [1-a,1-b,2-a], bagof(X, Y^member(X-Y, [1-a,2-b]), [1,2]).
case(dict) :- X = _{a:1, b:"two"}, get_dict(a, X, 1), dict_pairs(X, _, [a-_,b-_]).
case(cyclic) :- X = f(X, Y), Y = g(X), copy_term(X, Z), Z = f(_, _), cyclic_term(Z).
case(assigned) :- atom_codes(abc, L), setarg(1, L, 0'x), atom_codes(xbc, L), T = f(L), nb_setarg(1, T, done), T == f(done).

% numbers
case(numbers) :-
    X is 7**77 mod 10**20, Y is X rdiv 3, Z is tan(0.5) + max(1, 2.0), succ(P, 10), plus(1, Q, 5),
    Y > 0, Z > 2, P-Q == 9-4.
case(counted) :- findall(X, ( between(18446744073709551610, 18446744073709551615, X) ), L), length(L, 6).
case(flag) :- flag(refused, _, 1), flag(refused, N, N+1), N == 1.

% questions
case(operators) :-
    op(700, xfx, ===>), findall(P-T, current_op(P, T, ===>), L), L == [700-xfx], op(0, xfx, ===>), X = [op(200, xfy, ^)], op(200, xfy, ^), X = [_].
case(flags) :-
    create_prolog_flag(refused_flag, f(1), [type(term)]), current_prolog_flag(refused_flag, f(1)), current_prolog_flag(bounded, false).
case(properties) :-
    findall(P, predicate_property(len(_, _), P), L), memberchk(number_of_clauses(2), L), nth_clause(len(_, _), 2, R), clause(H, _, R), H = len(_, _).
case(known) :- findall(N/A, ( current_predicate(N/A), memberchk(N, [len,pick]) ), L), msort(L, [len/2,pick/2]).
case(abolished) :- assertz(short_lived(1)), abolish(short_lived/1), \+ catch(short_lived(_), _, fail).

% modules and declarations
case(modules) :-
    m2:assertz(there(1)), add_import_module(m3, m2, start), m3:there(X), X == 1, delete_import_module(m3, m2),
    m2:export(there/1), m4:import(m2:there/1), m4:there(1), module_property(m2, exports(L)), L == [there/1].
case(declared) :-
    dynamic([(declared1/1, declared2/2), declared3/0]), predicate_property(declared2(_, _), dynamic), discontiguous(declared4/1),
    multifile((m5:declared5/0, declared6//1)).
case(tabled) :- table(tabled_path/2), abolish(tabled_path/2).
case(fast_record) :-
    freeze(X, Y = awake),
    '$fast_record'(item(X,Y,X), H),
    '$fast_record'(H, Outer),
    garbage_collect,
    '$fast_recorded'(Outer, Copy),
    '$fast_recorded'(Copy, item(go,B,go)),
    B == awake, var(X), var(Y).

:- table tails_of/2, mixed_answer/1.
tails_of(X,X).
tails_of(X,Y) :- tails_of(X,C), C=[_|Y].
mixed_answer(f(1)).
mixed_answer(f(_)).
mixed_answer(f(1)).
case(answer_images) :-
    abolish_all_tables, findall(X,mixed_answer(X),Xs), length(Xs,2),
    once(tails_of([a,b,c],_)), abolish_table_subgoals(mixed_answer(_)),
    findall(T,tails_of([a,b,c],T),Ts), msort(Ts,[[],[a,b,c],[b,c],[c]]).
% A retained conditional answer, also read after unrelated rows go away.
:- table opposite/1, maybe_value/1, discardable/1.
opposite(a) :- tnot(opposite(b)).
opposite(b) :- tnot(opposite(a)).
maybe_value(X) :- opposite(a), copy_term(X,_).
discardable(_).
case(conditional) :-
    abolish_all_tables,
    discardable(1), discardable(2), discardable(3),
    call_delays((maybe_value(X), abolish_table_subgoals(discardable(_)),
                 discardable(4), garbage_collect, X = ready), D),
    D == user:maybe_value(ready),
    call_residual_program(opposite(a), [(opposite(a):-tnot(opposite(b))),
                                        (opposite(b):-tnot(opposite(a)))]).

:- table capture_pair/2, remember_input/2, saved_min(+,lattice(minimum/3)).
:- table selected_term(+,lattice(keep_older/3)).
capture_pair(X,Y) :- freeze(X,(Y=ready)).
remember_input(X,A) :- get_attr(X,foo,holds(A)).
saved_min(X,9) :- dif(X,banana).
saved_min(X,5) :- dif(X,banana).
minimum(A,B,C) :- C is min(A,B).
selected_term(k,X) :- dif(X,banana).
selected_term(k,X) :- dif(X,apricot).
keep_older(X,_,X).
case(conditional_variables) :-
    abolish_all_tables,
    capture_pair(A,B), garbage_collect, A=go, B==ready,
    put_attr(X,foo,holds(Q)), remember_input(X,Reply), Reply=shared, Q==shared,
    once(saved_min(Y,Cost)), Cost==5, \+ (Y=banana),
    once(selected_term(k,V)), \+ (V=banana), V=apricot.
case(shifted_domains) :-
    X in 1\/4..6, Y #= 10-X, 3*Y #>= 14, Y #< 6, X == 5, Y == 5.
case(long_numbers) :- F is 2**200, X in 1..F, Y #= X*X+F, X #> F-3, findall(Y, label([X]), [_, _, _]).
case(later_turn) :-
    freeze(X, garbage_collect), X in 1..5, Y in 0..100, Z in 0..100, X+2*Y #= 2*Z+1, \+ X = 4, X = 3.
case(moved_constraints) :-
    [X, Y, Z] ins 0..5, X+Y #= Z+1, X #< 1, garbage_collect, Z #> 3, garbage_collect, Y == 5, Z == 4.
case(formula_and_table) :-
    [X, Y] ins 1..9, B #<==> X*Y+1 #> 70, tuples_in([[X, Z]], [[7, 1], [8, 2], [9, 3]]), B = 1, garbage_collect, X #< 9, Y == 9, Z == 2.
case(different_numbers) :-
    length(L, 5), L ins 1..5, all_distinct(L), L = [1, 2|R], garbage_collect, R = [_, _, 3], findall(R, labeling([ff], R), [_, _]).
:- table estimate(min).
estimate(4).
estimate(2) :- opposite(a).
case(conditional_value) :-
    abolish_all_tables,
    call_delays(estimate(V),D), V==4, D==estimate(4), garbage_collect,
    answer_residual(estimate(4),tnot(estimate(2))), \+ tnot(estimate(_)).
:- table reduced(lattice(minimum/3)), adjusted(lattice(plus/3)).
reduced(4).
reduced(2) :- opposite(a).
adjusted(N) :- reduced(N).
adjusted(3) :- opposite(a).
case(conditional_fold) :-
    abolish_all_tables,
    discardable(1), discardable(2), discardable(3),
    findall(V,adjusted(V),[4,5]),
    abolish_table_subgoals(discardable(_)), discardable(4), garbage_collect,
    answer_residual(adjusted(4),tnot(opposite(a))),
    answer_residual(adjusted(5),opposite(a)),
    abolish_table_subgoals(opposite(a)),
    \+ current_table(adjusted(_),_).
:- table exists_open/1, private_min(lattice(minimum/3)), selected_box(first).
exists_open(X) :- tnot(exists_open(X)).
private_min(4).
private_min(2) :- exists_open(_).
selected_box(box(X)) :- opposite(a), dif(X,red).
selected_box(box(X)) :- dif(X,blue).
case(private_minimum) :-
    abolish_all_tables,
    findall(V,private_min(V),[4,2]), garbage_collect,
    answer_residual(private_min(2),exists_open(X)), var(X),
    answer_residual(private_min(4),tnot(exists_open(Y))), var(Y),
    abolish_table_subgoals(exists_open(_)), \+current_table(private_min(_),_).
case(selected_restrictions) :-
    abolish_all_tables,
    findall(C-D,(call_delays(selected_box(T),D), T=box(X), garbage_collect,
                 member(C,[red,blue]), X=C),[blue-opposite(a),red-tnot(opposite(a))]).
:- table doubled(lattice(plus/3)).
doubled(1) :- opposite(a).
doubled(1) :- opposite(a).
case(repeated_fold) :-
    abolish_all_tables,
    findall(V,doubled(V),[2]), garbage_collect,
    answer_residual(doubled(2),opposite(a)), \+ answer_residual(doubled(1),_).
case(read_attributes) :-
    setup_call_cleanup(set_prolog_flag(var_tag,attvar),
        ( term_string(item(X,Y,X),"item(X{flag:Y},Y,X)"), get_attr(X,flag,A),A==Y,
          garbage_collect, copy_term(item(X,Y),item(V,W)), get_attr(V,flag,B), B==W ),
        set_prolog_flag(var_tag,dict)).
:- table fold_seed/1, fold_product(lattice(plus/3)).
fold_seed(1).
fold_seed(2).
fold_seed(1) :- fold_product(_).
fold_product(1) :- fold_seed(_), garbage_collect, fold_seed(_), garbage_collect.
case(recursive_fold) :-
    abolish_all_tables,
    findall(V,fold_product(V),[4]), garbage_collect,
    findall(V,fold_product(V),[4]).
:- table above_once/0, uncertain_total(lattice(plus/3)).
above_once :- uncertain_total(N), N>=2.
uncertain_total(1) :- tnot(above_once).
uncertain_total(1).
case(score_guard) :-
    abolish_all_tables,
    findall(V,uncertain_total(V),Vs),msort(Vs,[1,2]),garbage_collect,
    call_delays(above_once,above_once),
    answer_residual(uncertain_total(1),above_once),
    answer_residual(uncertain_total(2),tnot(above_once)),
    discardable(1),discardable(2),discardable(3),
    abolish_table_subgoals(discardable(_)),discardable(4),garbage_collect,
    answer_residual(uncertain_total(2),tnot(above_once)),
    abolish_table_subgoals(above_once), \+ current_table(uncertain_total(_),_).
:- table checked_score/0, scored(lattice(plus/3)).
checked_score :- scored(N), integer(N), M is N+1, M=3.
scored(1).
scored(1) :- tnot(checked_score).
case(score_chain) :-
    abolish_all_tables,
    findall(V,scored(V),[1,2]), garbage_collect,
    call_delays(checked_score,checked_score),
    answer_residual(scored(1),checked_score),
    answer_residual(scored(2),tnot(checked_score)).
:- table preferred(lattice(nearer/3)).
nearer(A,B,C) :- X is abs(A-5), Y is abs(B-5), (X =< Y -> C=A ; C=B).
preferred(1).
preferred(7) :- maybe_value(X), X=red.
preferred(X) :- preferred(X).
case(local_keys) :-
    abolish_all_tables,
    findall(V,preferred(V),[1,7]), garbage_collect,
    answer_residual(preferred(1),tnot(maybe_value(red))),
    answer_residual(preferred(7),maybe_value(red)).
:- table closed_late(lattice(minimum/3)).
closed_late(5).
closed_late(3) :- maybe_value(X), X=red.
case(late_condition) :-
    abolish_all_tables,
    discardable(1), discardable(2), discardable(3),
    findall(V,closed_late(V),[5,3]),
    abolish_table_subgoals(discardable(_)), discardable(4), garbage_collect,
    answer_residual(closed_late(5),tnot(maybe_value(red))),
    answer_residual(closed_late(3),maybe_value(red)),
    abolish_table_subgoals(maybe_value(_)),
    \+ current_table(closed_late(_),_).

before(observe_frame) :- get_prolog_backtrace(0,[]).
observe_frame(X) :-
    prolog_current_frame(F), garbage_collect,
    prolog_frame_attribute(F,argument(1),X),
    get_prolog_backtrace(3,[H|_],[frame(F)]),
    prolog_stack_frame_property(H,predicate(user:observe_frame/1)),
    prolog_frame_attribute(F,goal,observe_frame(X)), nonvar(X).
case(observe_frame) :- observe_frame(available).

% a table that follows its facts, is taken away and computed again
:- dynamic([followed/2], [incremental(true)]).
:- table reached/2 as incremental.
followed(1, 2). followed(2, 3). followed(3, 4).
reached(X, Y) :- followed(X, Y).
reached(X, Y) :- reached(X, Z), followed(Z, Y).
case(followed) :-
    retractall(followed(4, _)), aggregate_all(count, reached(1, _), 3), assertz(followed(4, 5)),
    aggregate_all(count, reached(1, _), 4), abolish_table_subgoals(reached(1, _)), aggregate_all(count, reached(_, _), 10).
% A parent retains evidence for a forgotten child, even across storage reclamation.
:- table via/1 as incremental.
:- dynamic([excluded/1], [incremental(true)]).
via(Y) :- reached(1,Y), \+ excluded(Y).
case(retained_reads) :-
    abolish_all_tables, retractall(followed(4,_)), aggregate_all(count, via(_), 3),
    abolish_table_subgoals(reached(1,_)), aggregate_all(count, via(_), 3),
    assertz(followed(4,5)), aggregate_all(count, via(_), 4).
case(incremental_queries) :-
    abolish_all_tables, retractall(followed(4,_)),
    aggregate_all(count, via(_), 3),
    once(incr_trans_depends(via(_),followed(1,_))),
    incr_invalidate_calls(followed(2,_)), once(incr_is_invalid(via(_))),
    incr_table_update, incr_invalid_subgoals([]).
:- dynamic observed_delta/1 as monotonic.
:- table adjustment/2 as (monotonic,lazy).
adjustment(N,X) :- observed_delta(Y), X is Y+N.
case(deliveries) :-
    abolish_all_tables, retractall(observed_delta(_)),
    \+ adjustment(3,_), assertz(observed_delta(1)), adjustment(3,4),
    findall(X,adjustment(3,X),[4]), assertz(observed_delta(2)),
    snapshot((assertz(observed_delta(3)),findall(X,adjustment(3,X),[4,5,6]))),
    findall(X,adjustment(3,X),[4,5]).
:- table (restricted/1, above_restricted/1) as incremental.
:- table announced/1 as monotonic.
:- dynamic notices/1.
announced(X) :- adjustment(3,X).
noted(new_answer,_:announced(X)) :- assertz(notices(X)).
case(arrivals) :-
    abolish_all_tables, retractall(observed_delta(_)), retractall(notices(_)),
    % A prior refusal may have occurred after registration. Reuse its
    % name so that a second query still installs exactly one observer.
    prolog_listen(announced/1,noted,[name(announcements)]), \+ announced(_),
    assertz(observed_delta(1)),garbage_collect,assertz(observed_delta(2)),
    assertz(observed_delta(2)),findall(X,notices(X),[4,5]),
    findall(X,announced(X),[4,5]), prolog_unlisten(announced/1,noted).
restricted(X) :- excluded(X), X < 5.
above_restricted(X) :- garbage_collect, restricted(X).
case(revalidated) :-
    abolish_all_tables,retractall(excluded(_)),assertz(excluded(3)),
    findall(X,above_restricted(X),[3]),assertz(excluded(6)),
    findall(X,above_restricted(X),[3]),assertz(excluded(4)),
    findall(X,above_restricted(X),[3,4]).
:- table clear_on_read/1.
clear_on_read(X) :- discardable(X),abolish_all_tables.
case(clear_on_read) :-
    abolish_all_tables,findall(X,clear_on_read(X),Answers),Answers=[_|_],
    \+ current_table(clear_on_read(_),_).
% what is left of a goal, through a condition, a handler and a cut
asks_twice(X) :- shift(ask(A)), ( shift(ask(B)), B > A -> X = A-B ; X = none ), catch(( shift(ask(_)), throw(end) ), end, true), !.
answered(G, N) :- reset(G, ask(N), C), ( C == 0 -> true ; M is N+1, answered(C, M) ).
case(continued) :- answered(asks_twice(X), 1), X == 1-2.
later_answer(X) :- (shift(ask(_)) -> (X=a;X=b) ; X=c), garbage_collect.
case(retired_retry) :-
    findall(X-State,(call_cleanup(answered(later_answer(X),1),Exit=done),
                     (var(Exit) -> State=open ; State=closed)),[a-open,b-closed]).
case(import_ended) :-
    m6:assertz(here(1)), m6:export(here/1), m7:import(m6:here/1), findall(A, m7:current_predicate(here/A), L), L == [1],
    abolish(m7:here/1), \+ m7:current_predicate(here/_).
case(import_refused) :-
    m9:assertz(two(1)), m9:export(two/1), m10:assertz(two(2)), m10:export(two/1), m11:import(m9:two/1),
    catch(m11:import(m10:two/1), error(permission_error(_, _, _), _), true), m11:two(X), X == 1.
case(emptied) :- m8:assertz(there(1)), m8:dynamic(kept/1), abolish_module(m8), \+ m8:current_predicate(there/1).
case(marked) :- '$hide'(len/2), predicate_property(len(_, _), notrace), '$notransact'(m12:changed/1).
case(wrapped) :-
    '$wrap_predicate'(plain(_), outer, _, W, W), '$wrap_predicate'(plain(_), inner, _, V, (V, true)),
    findall(X, plain(X), L), L == [1,2],
    unwrap_predicate(plain/1, outer), unwrap_predicate(plain/1, inner), plain(2).
case(watched) :-
    prolog_listen(heard/1, hears), retractall(heard(_)), assertz(heard(1)), assertz(heard(2)), retract(heard(1)),
    prolog_unlisten(heard/1, hears), findall(X, heard(X), L), L == [2].
:- dynamic notified/1.
receive_change(Action,Ref) :-
    '$clause'(notified(X),_,Ref,_), nb_setval(received,Action-X), garbage_collect.
case(bulk_change) :-
    prolog_unlisten(notified/1,receive_change), retractall(notified(_)),
    nb_setval(received,none), prolog_listen(notified/1,receive_change),
    transaction((assertz(notified(1)),assertz(notified(2)),nb_getval(received,none)),[bulk(true)]),
    prolog_unlisten(notified/1,receive_change),
    nb_getval(received,assertz-2), findall(X,notified(X),[1,2]).
case(undo_change) :-
    prolog_unlisten(notified/1,receive_change), retractall(notified(_)),
    nb_setval(received,none), prolog_listen(notified/1,receive_change),
    catch(transaction((asserta(notified(3)),throw(stop))),stop,true),
    prolog_unlisten(notified/1,receive_change),
    nb_getval(received,rollback(asserta)-3), \+ notified(_).
case(watched_record) :-
    forall(recorded(watched, _, Old), erase(Old)), prolog_listen(erase, hears), recordz(watched, 1, R), erase(R), prolog_unlisten(erase, hears), \+ recorded(watched, _).
case(grown_list) :-
    freeze(T, T = [a, b]), length([x|T], N), N == 3, freeze(E, (E = [] ; E = [a])), findall(M, length([x|E], M), L), L == [1, 2].
case(membership) :-
    memberchk(k(X), [j(1), k(f(_, _)), k(2)]), nonvar(X), L = [a|_], memberchk(b(_), L), L = [_, Y|_], nonvar(Y),
    freeze(Z, Z == c), memberchk(Z-V, [a-1, b-2, c-3]), V == 3.
case(catcher_wakes) :-
    freeze(X, fail), catch(catch(throw(b(f(_))), b(X), true), b(Y), true), nonvar(Y), var(X),
    freeze(Z, true), catch(throw(b(f(_))), b(Z), true), nonvar(Z).
case(throwing_condition) :-
    freeze(X, (garbage_collect, throw(secondary))),
    catch(catch(throw(error(primary,c)), X, fail), error(primary,c), true), var(X).
case(rounding) :-
    A is 1.0/3, B is roundtoward(sin(1r3)+2.0**1r3, to_positive),
    A =:= 1.0/3, B > 1.
case(demand_column) :-
    retractall(made(_,_)),
    assertz(made(k(f(1)),a)), assertz(made(_,wild)),
    assertz(made(k(f(2)),b)), assertz(made(k(_),open)), assertz(made(k(f(1)),a)),
    findall(X,made(k(f(1)),X),[a,wild,open,a]),
    asserta(made(k(f(1)),first)),
    findall(Y,made(k(f(1)),Y),[first,a,wild,open,a]),
    \+ made(k(f(2)),a).
case(saved_clause) :-
    retractall(kept(_)),
    assertz((kept(f(X,Y)) :- plain(X),plain(Y)), R),
    clause(kept(_),_,S), erase(R), garbage_collect_clauses,
    assertz(kept(f(other,one)), T), garbage_collect, garbage_collect_clauses,
    '$clause'(kept(f(A,B)), (plain(A),plain(B)), S, [0=_,1=A,2=B]),
    '$clause'(kept(f(C,D)), (plain(C),plain(D)), R, [0=_,1=C,2=D]),
    A\==C, B\==D, \+ clause(_,_,R), clause(kept(f(other,one)),true,T),
    erase(T), garbage_collect_clauses.
case(by_reference) :- assertz(m14:kept(1), R), clause(H, true, R), H == m14:kept(1), nth_clause(P, _, R), P = m14:kept(_), erase(R).
case(graph) :-
    term_factorized(f(g(a), g(a)), T, L), T = f(_, _), L = [_=g(a)],
    shared(60, a, S), term_automaton(S, A), nonvar(A).
case(supplied) :-
    gensym(supplied, Name), G =.. [Name, X],
    setup_call_cleanup(asserta((user:exception(undefined_predicate, N/1, retry) :- H =.. [N, 1], assertz(H)), R), G, erase(R)), X == 1.
case(supplied_value) :-
    gensym(supplied, Name),
    setup_call_cleanup(asserta((user:exception(undefined_global_variable, N, retry) :- nb_setval(N, f(_))), R),
                       nb_getval(Name, f(_)), erase(R)).
case(indexed) :- reload_library_index, \+ catch(nowhere_at_all, error(existence_error(_, _), _), fail).
case(in_use) :-
    findall(A, current_functor(pick, A), L), memberchk(2, L), flag(refused_key(1), _, 1), findall(K, current_flag(K), Ks), memberchk(refused_key(_), Ks).

% files, dates, processes
case(files) :-
    absolute_file_name('a/../b/./c.pl', F, []), file_base_name(F, B), file_name_extension(N, E, B), N-E == c-pl,
    file_directory_name(F, D), directory_file_path(D, x, P), atom(P), \+ exists_file(P), exists_directory('/').
case(temporary) :-
    tmp_file_stream(text, F, S), format(S, "kept(1).~nkept(2).~n", []), close(S), size_file(F, N), N == 18, time_file(F, T), T > 0,
    clean(kept), load_files(user:F, [silent(true)]), findall(X, kept(X), L), delete_file(F), L = [_|_].
case(directory) :- directory_files('/', L), memberchk(tmp, L), expand_file_name('/{t,x}mp', E), E = [_|_].
case(dates) :-
    stamp_date_time(0, D, 'UTC'), date_time_stamp(D, S), S =:= 0, format_time(atom(A), '%a, %d %b %Y %T GMT', D, posix), A == 'Thu, 01 Jan 1970 00:00:00 GMT',
    parse_time('1970-01-01T00:00:10Z', T), T =:= 10.
case(process) :- process_create('/bin/true', [a, "b", 1], [process(P), env(['A'=b]), cwd('/')]), process_wait(P, S), S == exit(0).
case(hash) :- sha_hash(abc, H, [algorithm(sha256)]), length(H, 32), hash_atom(H, A), atom_length(A, 64).
case(heap) :- list_to_heap([3-c,1-a,2-b], H), get_from_heap(H, 1, a, H1), heap_size(H1, 2).
case(process_facts) :- statistics(cputime, X), number(X), statistics(process_cputime, Y), number(Y), current_prolog_flag(pid, Z), integer(Z).

% texts that are loaded, also with a hook that rewrites them
case(loaded) :-
    clean(loaded), open_string("loaded(1). loaded(X) :- X = 2, atom(a). :- true.", S),
    load_files(user:refused_text, [stream(S), silent(true)]), findall(X, loaded(X), L), L = [_|_].
case(unloaded) :-
    ( text_file(F) -> true ; tmp_file(refused, F), assertz(text_file(F)) ), open(F, write, S),
    format(S, ":- module(refused_m, [un/1]).~nun(1).~n:- initialization(true).~n:- initialization(true, program).~n", []), close(S),
    load_files(m13:F, [imports([un/1]), silent(true)]), findall(P, source_file_property(F, P), L), L = [_|_],
    unload_file(F), \+ source_file(F), \+ catch(m13:un(_), _, fail), delete_file(F).
case(promised) :-
    ( promised_file(F) -> true ; tmp_file(refused, F0), atom_concat(F0, '.pl', F), assertz(promised_file(F)) ),
    setup_call_cleanup(open(F, write, S), format(S, ":- module(refused_p, [memberchk/2]).~nmemberchk(_, mine).~n", []), close(S)),
    gensym(promised, M), format(string(T), ":- autoload('~w', [memberchk/2]). used(X) :- memberchk(a, X).", [F]),
    open_string(T, In), load_files(M:M, [stream(In), silent(true)]), M:used(X), X == mine, delete_file(F).
case(sources) :- findall(F, source_file(F), L), L = [_|_], findall(P, ( member(F, L), source_file_property(F, P) ), Ps), Ps = [_|_].
case(library) :- use_module(library(assoc)), list_to_assoc([a-1], A), get_assoc(a, A, 1).
case(phrase) :- phrase(numbers(L), `1,22,333`), L == [1,22,333].
:- quasi_quotation_syntax(fragment).
fragment(Content,[X],Names,pair(X,Y,T)) :-
    memberchk('Y'=Y,Names),
    with_quasi_quotation_input(Content,S,read(S,T)).
case(quotation) :-
    term_string(T,"p({|fragment(X)||child(a).|},X,Y)",[variable_names(Names)]),
    T=p(pair(A,B,child(a)),X,Y),Names==['X'=X,'Y'=Y],A==X,B==Y,A\==B.
case(collected_quotation) :-
    term_string(T,"p({|fragment(X)||α|},X,Y)",[quasi_quotations(Q),subterm_positions(_)]),
    Q=[quasi_quotation(fragment(X),[945],['X'=X,'Y'=Y],R)], T==p(R,X,Y).
:- dynamic watching/0, exception_seen/1.
user:prolog_trace_interception(Port,Frame,_,continue) :-
    watching, !,
    ( Port=exception(packet(X)), prolog_frame_attribute(Frame,goal,raise_packet) ->
        garbage_collect, assertz(exception_seen(X))
    ; true ).
user:prolog_trace_interception(call,Frame,_,leap) :-
    garbage_collect,prolog_frame_attribute(Frame,goal,plain(X)),var(X),
    flag(observed,_,1).
case(observed_call) :-
    flag(observed,_,0),
    setup_call_cleanup(spy(plain/1),findall(X,plain(X),[1,2]),(nospyall,nodebug)),
    flag(observed,1,0).
raise_packet :- throw(packet(held)).
case(observed_exception) :-
    retractall(exception_seen(_)),
    setup_call_cleanup(assertz(watching,Ref),
        (trace,catch(raise_packet,packet(X),true),notrace,X==held),
        (nodebug,erase(Ref))),
    findall(A,exception_seen(A),[held]).
:- dynamic edition/1.
case(saved_view) :-
    retractall(edition(_)),assertz(edition(a)),assertz(edition(b)),
    setup_call_cleanup(db_snapshot(S),
        (retractall(edition(_)),assertz(edition(c)),garbage_collect_clauses,
         findall(X,(db_snapshot_call(S,edition(X)),garbage_collect),[a,b]),
         db_snapshot_clause(S,edition(a),true)),
        db_snapshot_close(S)).
case(discarded_view) :-
    retractall(edition(_)),assertz(edition(a)),
    transaction((assertz(edition(b)),transaction(db_snapshot(S)),
                 retractall(edition(_)),findall(X,db_snapshot_call(S,edition(X)),[a,b]))),
    catch((db_snapshot_call(S,edition(_)),fail),error(existence_error(db_snapshot,S),_),true).
:- table recurring(lattice(lesser/3)), uncertain/0.
lesser(A,B,C) :- C is min(A,B).
uncertain :- tnot(uncertain).
recurring(4).
recurring(V) :- recurring(V).
recurring(2) :- uncertain.
case(feedback) :-
    abolish_all_tables,findall(V,recurring(V),[4,2]),
    answer_residual(recurring(4),tnot(uncertain)),answer_residual(recurring(2),uncertain).
:- table itinerary(lattice(preferred_path/3)).
preferred_path(P,Q,R) :- length(P,X),length(Q,Y),(X<Y -> R=P ; R=Q).
itinerary(P) :- itinerary(P).
itinerary([a,b]).
itinerary([b]) :- uncertain.
case(selector) :-
    abolish_all_tables,findall(P,itinerary(P),[[a,b],[b]]),garbage_collect,
    answer_residual(itinerary([a,b]),tnot(uncertain)),answer_residual(itinerary([b]),uncertain).
% A refusal must neither seal a partial series nor orphan an open
% proof when an engine is closed before the caller reads the table.
:- table bounded_rows/1 as max_answers(1).
:- table bounded_shapes/1 as answer_abstract(1).
:- table from_engine/1 as shared.
:- table engine_premise/0.
bounded_rows(a).
bounded_rows(b).
bounded_shapes(f(g(h(x)))).
from_engine(X) :- engine_premise, X=ok.
engine_premise :- tnot(engine_premise).
case(count_restraint) :-
    abolish_all_tables,
    findall(X-D,call_delays(bounded_rows(X),D),[a-true,Y-C]),
    var(Y),C==user:bounded_rows(Y).
case(radial_restraint) :-
    abolish_all_tables,set_prolog_flag(max_table_answer_size_action,bounded_rationality),
    findall(X-D,call_delays(bounded_shapes(X),D),[f(g(V))-C]),
    var(V),C==user:bounded_shapes(f(g(V))).
case(table_handoff) :-
    abolish_all_tables,
    setup_call_cleanup(engine_create(X,from_engine(X),Engine),engine_next(Engine,ok),
                       engine_destroy(Engine)),
    current_table(from_engine(_),_),garbage_collect,
    call_delays(from_engine(Y),D),Y==ok,D\==true.
case(kept_scalars) :-
    findall(X,(between(1,25,X);X=end;dif(X,ban);X=last),List,[tail]),
    garbage_collect, numlist(1,25,Prefix), append(Prefix,[end,A,last,tail],List),
    \+ A=ban, A=ok.
case(code_prefix) :-
    '$code_prefix'("β",T,[945,946,947],R), garbage_collect,
    T == [945], R == [946,947].
numbers([N|Ns]) --> digits(Ds), { number_codes(N, Ds) }, ( "," -> numbers(Ns) ; { Ns = [] } ).
digits([D|T]) --> [D], { code_type(D, digit) }, digits(T).
digits([D]) --> [D], { code_type(D, digit) }.

asked(G) :- ( clause(G, _) -> call(G) ; true ).
:- dynamic((before/1, after/1)).

wrong(N, Why) :-
    clause(case(N), _), between(1, 2, _),
    ( catch(( case(N) -> Why = [] ; Why = [fails] ), E, Why = [E]) ), Why \== [].
:- initialization((
    findall(N-W, wrong(N, W), Ws), findall(N, clause(case(N), _), Cs), length(Cs, C),
    ( Ws == [] -> format("PASS: ~d goals that ask for memory~n", [C]) ; format("FAIL: ~q~n", [Ws]), halt(1) ), halt )).
