% Terms that change in place: setarg/3, nb_setarg/3, nb_linkarg/3 and the
% global variables. A law has a goal, a result and what the result is after
% the goal, as in SWI-Prolog. A case is a goal that must succeed, twice in one
% session. refusal.c runs the cases with every request for memory refused.

:- dynamic(mk/1).
mk(count(0)).
:- dynamic(case/1).

% a record whose saved value is the present value still undoes a later permanent write
law(record_kept, (A1 = count(0), ( setarg(1,A1,1), setarg(1,A1,0), nb_setarg(1,A1,5), fail ; true )),
    A1, is(count(0))).
law(no_record, (A2 = count(0), ( nb_setarg(1,A2,5), fail ; true )),
    A2, is(count(5))).
% a record in an inner interval does not protect an outer reader's later view once the inner choice is gone
law(inner_record, (A3 = count(0), ( ( setarg(1,A3,1), fail ; true ), nb_setarg(1,A3,5), fail ; true )),
    A3, is(count(5))).
law(cut_record, (A4 = count(0), ( ( ( setarg(1,A4,1) ; true ), ! , nb_setarg(1,A4,5) ) , fail ; true )),
    A4, fails).
law(two_readers, (A5 = count(0), ( member(X5,[1,2]), nb_setarg(1,A5,X5), setarg(1,A5,9), fail ; true )),
    A5, is(count(2))).
% binding an argument is a logged write of the same location
law(bound_since, (A6 = count(X6), ( X6 = 1, nb_setarg(1,A6,2), fail ; true )),
    [A6,X6], is([count(A),A])).
law(bound_before, (A7 = count(X7), X7 = 1, ( nb_setarg(1,A7,2), fail ; true )),
    [A7,X7], is([count(2),2])).
% the same constant in two activations is two terms
law(two_calls, (mk(A8), mk(B8), nb_setarg(1,A8,5)),
    [A8,B8], is([count(5),count(0)])).
law(two_same_call, (mk(A9), B9 = A9, nb_setarg(1,A9,5)),
    [A9,B9], is([count(5),count(5)])).
% the stored value is a copy; a linked value is not
law(copy, (A10 = count(0), nb_setarg(1,A10,f(Y10)), Y10 = 7),
    [A10,Y10], is([count(f(_)),7])).
law(link, (A11 = count(0), nb_linkarg(1,A11,f(Y11)), Y11 = 7),
    [A11,Y11], is([count(f(7)),7])).
law(link_undone, (A12 = count(0), Y12 = _, ( nb_linkarg(1,A12,f(Y12)), Y12 = 7, fail ; true )),
    [A12,Y12], is([count(f(A)),A])).
law(nested, (A13 = r(s(0)), arg(1,A13,S13), ( nb_setarg(1,S13,9), fail ; true )),
    [A13,S13], is([r(s(9)),s(9)])).
law(replaced, (A14 = r(s(0)), arg(1,A14,S14), nb_setarg(1,A14,t), nb_setarg(1,S14,9)),
    [A14,S14], is([r(t),s(9)])).
% handlers and collections are readers like any other
law(thrown, (A15 = count(0), catch((setarg(1,A15,1), nb_setarg(1,A15,2), throw(x)), x, true)),
    A15, is(count(0))).
law(thrown_keep, (A16 = count(0), catch((nb_setarg(1,A16,2), throw(x)), x, true)),
    A16, is(count(2))).
law(collected, (A17 = count(0), findall(X17,(member(X17,[a,b]), arg(1,A17,N17), M17 is N17+1, nb_setarg(1,A17,M17)),L17)),
    [A17,L17], is([count(2),[a,b]])).
law(collected_b, (A18 = count(0), findall(N18,(member(_,[a,b]), arg(1,A18,N18), M18 is N18+1, setarg(1,A18,M18)),L18)),
    [A18,L18], is([count(0),[0,0]])).
law(negated, (A19 = count(0), \+ \+ ( setarg(1,A19,1), nb_setarg(1,A19,2) )),
    A19, is(count(0))).
law(forall_keep, (A20 = count(0), forall(member(X20,[1,2,3]), nb_setarg(1,A20,X20))),
    A20, is(count(3))).
law(global_mixed, (nb_setval(g,0), ( b_setval(g,1), nb_setval(g,5), fail ; nb_getval(g,V21) )),
    V21, is(5)).
law(global_same, (nb_setval(g,0), ( b_setval(g,0), nb_setval(g,5), fail ; nb_getval(g,V22) )),
    V22, is(5)).
% Variables that refer to one another are written with one name, others are not.
law(written, (named([x,y,x,y],T23,[]), format(string(S23),"~w",[T23]), term_string(U23,S23)),
    U23, is([A,B,A,B])).
% A head variable that is met first within a term is an argument of that term,
% and one that is met first as an argument of the head is that of the call.
law(met_in_a_term, (F23 = h(_,b), in_a_term(F23,5,A23), nb_setarg(1,F23,n)),
    [F23,A23], is([h(n,b),5])).
law(met_before_a_term, (F24 = h(_,b), before_a_term(t(1),F24,A24), nb_setarg(1,F24,n)),
    [F24,A24], is([h(n,b),t(1)])).
law(met_in_two_terms, (F25 = h(_,b), G25 = h(_,c), in_two_terms(F25,G25,A25), nb_setarg(1,F25,n)),
    [F25,G25,A25], is([h(n,b),h(n,c),n])).
law(met_deep_in_a_term, (F26 = h(_,_), deep_in_a_term(F26,A26), nb_setarg(1,F26,n)),
    [F26,A26], is([h(n,g(n)),n])).
law(changed_in_the_rule, (F27 = h(_,b), change_in_a_term(F27,5,F27,A27)),
    [F27,A27], is([h(n,b),n])).
law(changed_after_the_call, (F28 = h(_,b), change_before_a_term(t(1),F28,F28,A28)),
    [F28,A28], is([h(n,b),t(1)])).
law(term_in_itself, (in_itself(F29,_,F29,R29)),
    R29, is(k(none))).
law(term_in_itself_retried, (in_itself_retried(F30,_,F30,R30)),
    R30, is(k(k(2)))).
% The operation is known only when it is called.
law(called_by_name, (G31 = nb_setarg, T31 = f(a), call(G31,1,T31,b)),
    T31, is(f(b))).
% a goal keeps the arguments that it was called with, whatever becomes of its term
law(own_call, (G32 = between(1,3,X32), findall(X32,(G32,nb_setarg(2,G32,5)),L32)),
    L32, is([1,2,3])).
law(own_call_text, (G33 = sub_atom(ab,B33,1,_,S33), findall(B33-S33,(G33,nb_setarg(1,G33,xyz)),L33)),
    L33, is([0-a,1-b])).
law(own_call_listed, (G34 = current_op(P34,_,-), findall(P34,(G34,nb_setarg(3,G34,+)),L34), msort(L34,M34)),
    M34, is([200,500])).
% A walk that copies its input into its output, in a program that assigns arguments: each cell of the
% output is new, its elements are those of the input, and what is assigned later concerns one of them.
law(walk_copies_cells, (K40 = [a,b,c], walked(K40,[d],L40), setarg(1,L40,x), L40 = [_|M40], setarg(2,M40,[e])),
    [K40,L40], is([[a,b,c],[x,b,e]])).
law(walk_shares_elements, (K41 = [count(0),count(1)], walked(K41,[],L41), K41 = [C41|_], nb_setarg(1,C41,7)),
    [K41,L41], is([[count(7),count(1)],[count(7),count(1)]])).
law(walk_undone, (( walked([1,2],[3],L42), setarg(1,L42,x), fail ; walked([1,2],[3],L42) )),
    L42, is([1,2,3])).
law(walk_of_rest, (walked([1,2],R43,L43), R43 = [9], L43 = [_,_|T43], setarg(1,T43,y)),
    [R43,L43], is([[y],[1,2,y]])).
law(walk_into_variable, (V44 = v(L44), walked([1,2],[],L44), setarg(1,V44,z)),
    [V44,L44], is([v(z),z])).
law(walk_in_place, (V45 = v(_), arg(1,V45,L45), walked([1,2],[],L45), V45 = v(W45), setarg(1,W45,q)),
    [V45,L45,W45], is([v([q,2]),[q,2],[q,2]])).
law(walk_other_constructor, (grown(s(s(z)),N46), setarg(1,N46,t), grown(s(s(z)),M46)),
    [N46,M46], is([s(t),s(s(z))])).

:- dynamic(fact/1).
fact(1). fact(f(X,X)). fact(g(_,b)).
big(0, z) :- !.
big(N, f(N,T,_)) :- M is N-1, big(M, T).
upto(N, N, [N]) :- !.
upto(I, N, [I|T]) :- J is I+1, upto(J, N, T).
countdown(0, []) :- !.
countdown(1, [1,done|T]) :- !, countdown(0,T).
countdown(N,[N|T]) :- M is N-1, countdown(M,T).

% Making an argument free again exposes its original age. The writer
% and both orders must agree even if the constructor was unknown.
hidden_write(I,T,V) :- setarg(I,T,V).
older_pair(T) :- T = tick(tag,a).

case(setarg) :- big(20,T), setarg(1,T,x), arg(1,T,x), \+ ( setarg(2,T,y), fail ), arg(2,T,f(19,_,_)).
case(nb_setarg) :- big(20,T), big(12,V), nb_setarg(1,T,V), arg(1,T,f(12,_,_)).
case(nb_linkarg) :- big(20,T), big(12,V), nb_linkarg(1,T,V), arg(1,T,W), W == V.
case(count) :- C = c(0), ( member(_,[a,b,c,d,e]), arg(1,C,N), M is N+1, nb_setarg(1,C,M), fail ; true ), C == c(5).
case(push) :- S = s([]), ( member(X,[a,b(_),c]), arg(1,S,L), nb_setarg(1,S,[X|L]), fail ; true ), arg(1,S,[c,b(_),a]).
case(nb_setval) :- big(15,T), nb_setval(k1,T), nb_getval(k1,V), V = f(15,f(14,_,_),_).
% A target found only at the write may already have aliases, a waiting
% goal and an older alternative. A copy must still be independent.
case(closed_alias) :-
    string_codes("abc", A), A = [_|Tail], duplicate_term(A, Other),
    freeze(X, write_first(Tail, X)), garbage_collect, X = 120,
    A == [97,120,99], Other == [97,98,99].
case(closed_retry) :-
    string_codes("abc", A),
    findall(A, (member(K,[7,8]), replace_first(A,K), garbage_collect), Seen),
    Seen == [[7,98,99],[8,98,99]], A == [97,98,99].
case(closed_link) :-
    string_codes("abc", A), A = [_|Tail], nb_linkval(linked_codes,A),
    garbage_collect, write_first(Tail,7), nb_getval(linked_codes,B),
    B == [97,7,99], same_term(A,B).
case(closed_result) :-
    upto(1,360,L), L = [_|Tail], write_first(Tail,7),
    L = [1,7,3|_], last(L,360).
case(private_prefix) :-
    countdown(500,L), L = [500,499|_], length(L,501), last(L,done).
case(argument_age) :-
    older_pair(T), Younger = fresh(Y),
    hidden_write(2,T,_), arg(2,T,X),
    X @< Y, Younger == fresh(Y),
    keysort([Y-new,X-a,Y-last,X-b],Rows),
    Rows == [X-a,X-b,Y-new,Y-last],
    garbage_collect, X @< Y,
    msort([Y,X,Y],Ms), Ms == [X,Y,Y], compare(>,f(Y),f(X)).
case(alias_age) :-
    functor(V,vars,3), V = vars(A,B,C), A @< B, B @< C,
    findall(ok, ( C=A, garbage_collect, compare(<,C,B),
                  sort([B,C,A],L), L == [A,B],
                  with_output_to(atom(W), write(v(C,B,A))),
                  with_output_to(atom(W), write(v(A,B,A))) ), [ok]),
    A @< B, B @< C, keysort([C-c,B-b,A-a],S), S == [A-a,B-b,C-c].
case(owned_argument) :-
    T = an_argument(X), X = earlier, garbage_collect, write_first(T,later), X == later.
case(older_variable) :-
    keep(X), T = other_argument(X), garbage_collect, write_first(T,later), var(X).
case(b_setval) :- big(15,T), b_setval(k2,T), b_getval(k2,V), V == T, \+ ( b_setval(k2,no), fail ), b_getval(k2,W), W == T.
case(linkval) :- big(15,T), nb_linkval(k3,T), nb_getval(k3,V), V == T.
case(copy) :- big(20,T), copy_term(T,U), U = f(20,_,_), T = f(_,_,V), var(V).
case(duplicate) :- big(20,T), duplicate_term(T,U), U = f(20,_,_).
case(findall) :- findall(f(X,Y,X),member(X-Y,[1-a,Z-Z,3-_]),L), L = [f(1,a,1),f(A,B,C),f(3,_,3)], A == B, B == C.
case(findall4) :- findall(X,member(X,[a,b]),L,[c|T]), L = [a,b,c|U], U == T.
case(bagof) :- bagof(X-Y,member(X-Y-Z,[1-a-p,2-b-p,3-c-q]),L), Z = q, L = [3-c].
case(setof) :- setof(X,Y^member(X-Y,[c-1,a-2,b-_,a-3]),L), L == [a,b,c].
case(univ) :- upto(1,30,L), T =.. [f|L], functor(T,f,30), T =.. [G|M], G == f, M == L.
case(univ_vars) :- T = f(A,B,A), T =.. L, L = [f,X,Y,Z], X == A, Y == B, Z == A.
case(functor) :- functor(T,f,40), arg(40,T,x), T =.. [_|L], length(L,40).
case(length) :- length(L,40), L = [a|_], last(L,b).
case(args) :- big(6,T), findall(I-X,(arg(I,T,X),nonvar(X)),L), length(L,2).
case(sort) :- msort([c,f(_),b,X,1,a,X,2.5],L), length(L,8), sort(0,@>=,[1,2,3,2],[3,2,2,1]).
case(keysort) :- keysort([b-1,a-2,c-_,a-1],[a-2,a-1,b-1,c-_]).
case(predsort) :- upto(1,12,L), sort(1,@>,[f(1,a),f(2,b)],[f(2,b),f(1,a)]), length(L,12).
case(vars) :- big(10,T), term_variables(T,L), length(L,10).
case(codes) :- atom_codes(hello,L), atom_codes(A,L), A == hello, atom_chars(B,[w,o]), B == wo, atom_length(B,2).
case(concat) :- findall(X+Y,atom_concat(X,Y,abc),L), length(L,4).
case(subatom) :- findall(S,sub_atom(abcd,_,2,_,S),L), L == [ab,bc,cd].
case(number) :- number_codes(N,"123456789012345678901234567890"), number_codes(N,C), atom_codes(A,C), A == '123456789012345678901234567890'.
case(unify_cyclic) :- X = f(X,Y), copy_term(X,Z), Z = f(Z,W), var(W), var(Y).
case(catch) :- big(8,T), catch(( T = f(_,_,V), V = q, throw(ball(T)) ),ball(B),true), B = f(8,_,Q), Q == q, T = f(_,_,V2), var(V2).
case(negation) :- \+ ( X = f(Y), Y = 1, X = f(2) ), \+ \+ ( B = g(C,2), nb_setarg(1,B,[]), nonvar(B), C == [] ), var(C).
case(ite) :- ( big(4,T), T = f(4,_,_) -> setarg(3,T,z) ; fail ), arg(3,T,z).
case(assertz) :- big(10,T), assertz(fact(T)), fact(f(10,U,_)), U = f(9,_,_), retract(fact(f(10,_,_))).
case(clause) :- clause(sum([X|Xs],A,S),B), B = (C is A+X,sum(Xs,C,S)), var(C).
case(gc_loop) :- upto(1,200,L), sum(L,0,S), S =:= 20100.
case(sweep) :- atom_concat(swept_, name, A), X = f(X,A), freeze(V, V == A), garbage_collect_atoms, current_atom(B), B == A, !, X = f(_,B), var(V).
case(write) :- big(6,T), with_output_to(string(S), print(T)), string_length(S,N), N > 20.
case(format) :- format(atom(A),"~w ~q ~a ~d~t~20|~p",[f(_),'A',b,12,[1,2]]), atom_length(A,N), N >= 20.
case(read) :- term_to_atom(T,'foo(X,bar(Y),X,[1,2|Y])'), T = foo(A,bar(B),C,[1,2|D]), A == C, B == D.
case(term_string) :- term_string(T,"p(X,Y):-q(X),r(Y)"), T = (p(A,_):-q(B),_), A == B.
case(freeze) :- freeze(X,Y=1), freeze(X,Z=2), X = a, Y == 1, Z == 2.
case(frozen) :- freeze(X,true), copy_term(X,Y,G), var(Y), G = [_].
case(dif) :- dif(X,f(Y)), dif(X,b), \+ X = b, X = f(Z), Z = 1, \+ Y = 1.
case(when) :- when((nonvar(X);ground(Y)),Z=1), var(Z), Y = b, Z == 1, var(X).
case(put_attr) :- put_attr(X,mod,v(1)), put_attr(X,other,2), get_attr(X,mod,v(1)), del_attr(X,mod), \+ get_attr(X,mod,_), get_attr(X,other,2).
case(attr_copy) :- freeze(X,true), findall(X,member(_,[1,2]),[A,B]), A \== B, frozen(A,G), G \== true.
case(cleanup) :- setup_call_cleanup(S=1,member(X,[a,b]),nb_setval(k4,X)), X == a, S == 1.
case(cleanup_end) :- setup_call_cleanup(true,X=1,Y=2), X == 1, Y == 2.
case(cleanup_erase) :- setup_call_cleanup(assertz(fact(held),R),(fact(held),big(9,_)),erase(R)), \+ fact(held).
case(global_open) :- nb_setval(k5,f(_,_)), nb_getval(k5,V), V = f(1,2), \+ ( nb_getval(k5,W), W = f(3,_) ).
case(string) :- string_concat("abc",X,"abcdef"), X == "def", split_string("a,b,c",",","",L), L == ["a","b","c"].
case(snapshot) :- snapshot((assertz(fact(new)),fact(new))), \+ fact(new).
case(transaction) :- transaction((assertz(fact(tnew)),fact(tnew))), retract(fact(tnew)).
case(concurrent) :- concurrent_and(member(X,[1,2]),Y is X*2,[threads(2)]), X == 1, Y == 2.
case(race) :-
    first_solution(X, [(sleep(0.001), fail), first_solution(X,[X=ok],[])], [on_fail(continue)]),
    X == ok.
case(pinned_updates) :-
    retractall(edited_source(_)), abolish_all_tables, assertz(edited_source(a)),
    transaction(( engine_create(ok,assertz(edited_source(b)),E),
                  engine_next(E,ok),engine_destroy(E),
                  findall(X,edited_result(X),[a]) ),
                ( findall(Y,edited_result(Y),L), msort(L,[a,b]),
                  assertz(edited_source(c),Ref), transaction_updates([assertz(Ref)]) ),
                update_test),
    findall(Z,edited_result(Z),F),msort(F,[a,b,c]).
case(restore_updates) :-
    retractall(fact(update(_))),assertz(fact(update(old)),R),
    transaction((asserta(fact(update(one)),A),
                 \+ transaction((erase(R),erase(A),fail)),
                 erase(R),transaction_updates([asserta(A),erased(R)]))),
    findall(X,fact(update(X)),[one]).
case(flag_fork) :-
    create_prolog_flag(fork_value,start,[local(true),type(oneof([start,after,inside]))]),
    create_prolog_flag(fork_other,packed(left,right),[local(true),type(term)]),
    engine_create(V, (current_prolog_flag(fork_value,U),
                      set_prolog_flag(fork_value,inside),engine_yield(U),
                      current_prolog_flag(fork_other,V)), E),
    set_prolog_flag(fork_value,after), set_prolog_flag(fork_other,changed),
    engine_next(E,start),engine_next(E,packed(left,right)),engine_destroy(E),
    current_prolog_flag(fork_value,after),current_prolog_flag(fork_other,changed).
case(private_rows) :-
    thread_local(local_event/1),
    retractall(local_event(_)), assertz(local_event(main)),
    engine_create(X, (assertz(local_event(child)), local_event(X)), E),
    engine_next(E,child), engine_destroy(E), findall(A,local_event(A),[main]).
case(retained_query) :-
    dif(X,forbidden),
    engine_create(answer(X,Y), (engine_fetch(Y), engine_yield(sent(Y)), X=ok), E),
    engine_post(E,letter), engine_next(E,sent(letter)),
    engine_next(E,answer(ok,letter)), \+ engine_next(E,_), engine_destroy(E), var(X), var(Y).
case(retained_cleanup) :-
    engine_create(T, setup_call_cleanup(true,(dif(T,a),engine_yield(T)),true), E),
    engine_next(E,U), \+ (U=a), U=b, engine_destroy(E), \+ is_engine(E).
case(retained_request) :-
    engine_create(_, (engine_fetch(A),garbage_collect,engine_yield(answer(A)),
                      engine_fetch(B),engine_yield(answer(B))),E),
    engine_post(E,letter(X,X),answer(letter(U,V))), U==V, var(X), U\==X,
    engine_post(E,done,answer(done)),engine_destroy(E).
case(mailbox) :-
    message_queue_create(Q),
    thread_send_message(Q,other), thread_send_message(Q,answer(Y,Y)),
    thread_get_message(Q,answer(A,B),[timeout(0)]), A==B, A\==Y,
    thread_peek_message(Q,other), message_queue_property(Q,size(1)),
    message_queue_destroy(Q).
case(tabled) :- path(a,X), X == d.
case(assoc) :- list_to_assoc([a-1,b-2,c-3],A), put_assoc(d,A,4,B), get_assoc(c,B,3), assoc_to_keys(B,[a,b,c,d]).
case(nb_set) :- empty_nb_set(S), add_nb_set(a,S), add_nb_set(b,S), add_nb_set(a,S,N), N == false, findall(X,gen_nb_set(S,X),L), msort(L,[a,b]).
case(aggregate) :- aggregate_all(count,member(_,[a,b,c]),C), C == 3, aggregate_all(max(X),member(X,[1,5,2]),M), M == 5, aggregate_all(bag(X),member(X,[c,a]),B), B == [c,a].
case(distinct) :- findall(X,distinct(X,member(X,[a,b,a,c])),L), L == [a,b,c], findall(X,limit(2,member(X,[a,b,c])),K), K == [a,b].
case(forall) :- forall(member(X,[1,2,3]),X > 0), \+ forall(member(X,[1,2,3]),X > 1).
case(dcg) :- phrase(letters(L),[a,b,c],R), L == [a,b], R == [c].
case(same) :- A = f(X,g(X)), B = A, same_term(A,B), arg(2,A,P), arg(2,B,Q), same_term(P,Q).
case(variant) :- big(6,T), copy_term(T,U), T =@= U, \+ T == U, unify_with_occurs_check(T,U), T == U.
case(subsumes) :- subsumes_term(f(_,b),f(a,b)), \+ subsumes_term(f(a),f(_)).
% Values that stay from one query to the next. The goals take back what they bind.
case(kept_part) :- nb_getval(left,f(X,_)), arg(1,X,N), M is N+1, nb_setarg(1,X,M), nb_getval(part,Y), arg(1,Y,K), K == M.
case(kept_free) :- \+ \+ ( nb_getval(left,f(_,V)), nb_getval(free,W), V == W, V = g(_), W == V ).
case(kept_waiting) :- \+ \+ ( nb_getval(waits,w(X,Y)), \+ X = 0, var(Y), X = 1, Y == 1, \+ ( big(9,T), b_setval(waits,T), fail ) ).
case(kept_more) :- big(12,T), nb_getval(left,L), nb_setval(more,m(T,L)), nb_getval(more,M), nb_linkval(same,M), nb_setarg(2,M,[]), nb_getval(same,S), arg(2,S,[]).
letters([a,b]) --> [a,b].
write_first(T,X) :- nb_setarg(1,T,X).
replace_first(T,X) :- setarg(1,T,X).
keep(_).
sum([],S,S).
sum([X|Xs],A,S) :- B is A+X, sum(Xs,B,S).
:- dynamic([edited_source/1],[incremental(true)]).
:- table edited_result/1 as incremental.
edited_result(X) :- edited_source(X).
:- table path/2.
path(X,Y) :- edge(X,Y).
path(X,Y) :- path(X,Z), edge(Z,Y).
edge(a,b). edge(b,c). edge(c,d).

in_a_term(h(A,b),A,A).
before_a_term(A,h(A,b),A).
in_two_terms(h(A,b),h(A,c),A).
deep_in_a_term(h(A,g(A)),A).
change_in_a_term(h(A,b),A,F,B) :- nb_setarg(1,F,n), B = A.
change_before_a_term(A,h(A,b),F,B) :- nb_setarg(1,F,n), B = A.
in_itself(h(A,b,A),A,A,B) :- nb_linkarg(1,A,k(none)), B = A.
in_itself_retried(h(A,b,A),A,A,B) :- ( member(X,[1,2]), nb_linkarg(1,A,k(X)), fail ; true ), B = A.

before(kept_part) :- linked.
before(kept_free) :- linked.
before(kept_more) :- linked.
before(kept_waiting) :- freeze(X,(X > 0, Y = X)), nb_setval(waits,w(X,Y)).
after(cleanup_erase) :- \+ fact(held).
after(kept_part) :- still_linked.
after(kept_free) :- still_linked.
after(kept_more) :- still_linked, ( nb_current(more,M), nb_current(same,S) -> same_term(M,S), M = m(T,_), T = f(12,_,_) ; true ).
after(kept_waiting) :- nb_getval(waits,w(X,Y)), var(X), var(Y), \+ X = 0, \+ ( X = 2, Y \== 2 ).
linked :- nb_setval(left,f(box(0),_)), nb_getval(left,f(B,V)), nb_linkval(part,B), nb_linkval(free,V).
still_linked :- nb_getval(left,f(B,V)), nb_getval(part,P), nb_getval(free,F), var(V), V == F, same_term(B,P).
walked([], Ys, Ys).
walked([X|Xs], Ys, [X|Zs]) :- walked(Xs, Ys, Zs).
grown(z, z).
grown(s(N), s(M)) :- grown(N, M).
named([], [], _).
named([N|Ns], [V|Vs], E) :- memberchk(N-W, E), !, V = W, named(Ns, Vs, E).
named([N|Ns], [V|Vs], E) :- named(Ns, Vs, [N-V|E]).

holds(G, R, is(X)) :- !, call(G), !, R =@= X.
holds(G, _, fails) :- \+ call(G).
right(law(N)) :- law(N, G, R, X), \+ \+ catch(holds(G, R, X), _, fail).
right(case(N)) :- clause(case(N), _), \+ \+ ( asked(before(N)), apart(case(N)), apart(case(N)), apart(asked(after(N))) ).
asked(G) :- ( clause(G, _) -> call(G) ; true ).
% What a goal binds is taken back, as at the end of a query.
apart(G) :- \+ \+ catch(G, _, fail).

% One loop tries them all, and must come back for each of them.
check :-
    findall(law(N), clause(law(N, _, _, _), _), Ls),
    findall(case(N), clause(case(N), _), Cs),
    append(Ls, Cs, All),
    findall(T, right(T), Rs),
    subtract(All, Rs, Ws),
    (   Ws == []
    ->  length(Ls, L), length(Cs, C),
        format("PASS: ~d laws of assignment, ~d goals that change terms~n", [L, C])
    ;   format("FAIL: ~q~n", [Ws]), halt(1)
    ).
:- initialization(( check, halt )).
