% Goals that describe the attributes of variables: copy_term/3 and frozen/2.
:- use_module(laws).

:- discontiguous(law/3).

% Modules that describe their attribute, each in its own way.
removes:attribute_goals(X) --> { del_attr(X, removes) }, [removed(X)].
silent:attribute_goals(_) --> [].
nothing:attribute_goals(_) --> { fail }.
twice:attribute_goals(X) --> [first(X)].
twice:attribute_goals(X) --> [second(X)].
several:attribute_goals(X) --> [user:foo(X), several:bar, baz, (a, b), (c ; d), Y^p(Y)].
fresh:attribute_goals(X) --> [with(X, _New)].
raises:attribute_goals(X) --> { throw(ball(X)) }.
other:attribute_goals(X) --> { get_attr(X, other, V), put_attr(X, added, 1) }, [was(X, V)].
partner:attribute_goals(X) --> { get_attr(X, partner, Y), del_attr(Y, partner), del_attr(X, partner) }, [partners(X, Y)].
value:attribute_goals(X) --> { get_attr(X, value, V), del_attr(X, value), X = V }, [has(X)].
plain:attribute_goals(X) --> { get_attr(X, plain, V) }, [plain(X, V)].
added:attr_unify_hook(_, _).
value:attr_unify_hook(_, _).
plain:attr_unify_hook(_, _).

case(removes, X) :- put_attr(X, removes, 1).
case(silent, X) :- put_attr(X, silent, 1).
case(nothing, X) :- put_attr(X, nothing, 1).
case(twice, X) :- put_attr(X, twice, 1).
case(several, X) :- put_attr(X, several, 1).
case(fresh, X) :- put_attr(X, fresh, 1).
case(no_module, X) :- put_attr(X, no_such_module, 1).
case(three, X) :- put_attr(X, removes, 1), put_attr(X, plain, 2), put_attr(X, no_such_module, 3).
case(other, X-L) :- put_attr(X, other, L).
case(partner, X-Y) :- put_attr(X, partner, Y), put_attr(Y, partner, X).
case(partner_plain, X-Y) :- put_attr(X, partner, Y), put_attr(Y, partner, X), put_attr(X, plain, 1), put_attr(Y, plain, 2).
case(value, X) :- put_attr(X, value, 1).
case(value_first, X) :- put_attr(X, value, 1), put_attr(X, plain, 2).
case(value_last, X) :- put_attr(X, plain, 1), put_attr(X, value, 2).
case(frozen, X-Y) :- freeze(X, true), freeze(X, foo(Y)), freeze(Y, bar(X)).
case(frozen_part, X) :- freeze(X, true), freeze(X, foo(Y)), freeze(Y, bar(X)).
case(frozen_goals, X) :- freeze(X, (a, b)), freeze(X, lists:(c, d)), freeze(X, (lists:f, g)).
case(dif, X-Y) :- dif(X, Y), dif(X, a).
case(dif_deep, f(X, Y)) :- dif(X-Y, 1-2).
case(when, X-Y) :- when(?=(X, Y), foo), when((nonvar(X) ; ground(Y)), bar(X)).
case(cycle, X) :- X = f(X, V), freeze(V, foo(X)).
case(none, f(_, a)).

% copy_term/3 gives the goals in the order of the variables, frozen/2 one sorted
% conjunction for all of them. Neither changes the variables.
law((case(removes, T), copy_term(T, C, Gs)), C-Gs, [A-[removed(A)]]).
law((case(silent, T), copy_term(T, C, Gs)), C-Gs, [_-[]]).
law((case(nothing, T), copy_term(T, C, Gs)), C-Gs, [A-[put_attr(A, nothing, 1)]]).
law((case(twice, T), copy_term(T, C, Gs)), C-Gs, [A-[first(A)]]).
law((case(several, T), copy_term(T, C, Gs)), C-Gs, [A-[user:foo(A), several:bar, baz, (a, b), (c;d), B^p(B)]]).
law((case(fresh, T), copy_term(T, C, Gs)), C-Gs, [A-[with(A, _)]]).
law((case(no_module, T), copy_term(T, C, Gs)), C-Gs, [A-[put_attr(A, no_such_module, 1)]]).
law((case(three, T), copy_term(T, C, Gs)), C-Gs, [A-[removed(A), plain(A, 2), put_attr(A, no_such_module, 3)]]).
law((case(other, T), copy_term(T, C, Gs)), C-Gs, [A-B-[was(A, B)]]).
law((case(partner, T), copy_term(T, C, Gs)), C-Gs, [A-B-[partners(A, B)]]).
law((case(partner_plain, T), copy_term(T, C, Gs)), C-Gs, [A-B-[partners(A, B), plain(A, 1), plain(B, 2)]]).
law((case(value, T), copy_term(T, C, Gs)), C-Gs, [1-[has(1)]]).
law((case(value_first, T), copy_term(T, C, Gs)), C-Gs, [1-[has(1)]]).
law((case(value_last, T), copy_term(T, C, Gs)), C-Gs, [2-[plain(2, 1), has(2)]]).
law((case(frozen, T), copy_term(T, C, Gs)), C-Gs, [A-B-[freeze(A, user:true), freeze(A, user:foo(B)), freeze(B, user:bar(A))]]).
law((case(frozen_part, T), copy_term(T, C, Gs)), C-Gs, [A-[freeze(A, user:true), freeze(A, user:foo(B)), freeze(B, user:bar(A))]]).
law((case(frozen_goals, T), copy_term(T, C, Gs)), C-Gs, [A-[freeze(A, user:(a, b)), freeze(A, lists:(c, d)), freeze(A, user:(lists:f, g))]]).
law((case(dif, T), copy_term(T, C, Gs)), C-Gs, [A-B-[dif(B, A), dif(A, a)]]).
law((case(dif_deep, T), copy_term(T, C, Gs)), C-Gs, [f(A, B)-[dif(f(B, A), f(2, 1))]]).
law((case(when, T), copy_term(T, C, Gs)), C-Gs, [A-B-[when(?=(A, B), user:foo), when((nonvar(A);ground(B)), user:bar(A))]]).
law((case(none, T), copy_term(T, C, Gs)), C-Gs, [f(_, a)-[]]).
law((case(cycle, T), copy_term(T, C, Gs), C = f(D, V), D == C, Gs = [freeze(W, user:foo(E))], W == V, E == C), x, [x]).
law((case(removes, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-removed(A)]).
law((case(silent, T), frozen(T, G), copy_term_nat(T-G, R)), R, [_-true]).
law((case(nothing, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-put_attr(A, nothing, 1)]).
law((case(twice, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-first(A)]).
law((case(several, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-(baz, (a, b), several:bar, user:foo(A), (c;d), B^p(B))]).
law((case(fresh, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-with(A, _)]).
law((case(no_module, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-put_attr(A, no_such_module, 1)]).
law((case(three, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-(removed(A), plain(A, 2), put_attr(A, no_such_module, 3))]).
law((case(other, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-was(A, B)]).
law((case(partner, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-partners(A, B)]).
law((case(partner_plain, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-(partners(A, B), plain(A, 1), plain(B, 2))]).
law((case(value, T), frozen(T, G), copy_term_nat(T-G, R)), R, [_-has(1)]).
law((case(value_first, T), frozen(T, G), copy_term_nat(T-G, R)), R, [_-has(1)]).
law((case(value_last, T), frozen(T, G), copy_term_nat(T-G, R)), R, [_-(has(2), plain(2, 1))]).
law((case(frozen, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-(freeze(A, user:true), freeze(A, user:foo(B)), freeze(B, user:bar(A)))]).
law((case(frozen_part, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-(freeze(A, user:true), freeze(A, user:foo(B)), freeze(B, user:bar(A)))]).
law((case(frozen_goals, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-(freeze(A, lists:(c, d)), freeze(A, user:(a, b)), freeze(A, user:(lists:f, g)))]).
law((case(dif, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-(dif(B, A), dif(A, a))]).
law((case(dif_deep, T), frozen(T, G), copy_term_nat(T-G, R)), R, [f(A, B)-dif(f(B, A), f(2, 1))]).
law((case(when, T), frozen(T, G), copy_term_nat(T-G, R)), R, [A-B-(when((nonvar(A);ground(B)), user:bar(A)), when(?=(A, B), user:foo))]).
law((case(none, T), frozen(T, G), copy_term_nat(T-G, R)), R, [f(_, a)-true]).
law((case(Name, T), copy_term(T, A, As), copy_term(T, _, _), frozen(T, _), copy_term(T, B, Bs), \+ A-As =@= B-Bs), Name, []).
law((freeze(X, a), copy_term([X], Y, G), frozen(Y, F)), Y-G-F, [[Z]-[freeze(Z, user:a)]-true]).
law((case(twice,X),call_residue_vars(copy_term(box(X,X),box(Y,Z),G),Rs),
     Y==Z, G==[first(Y)], attvar(X), \+attvar(Y)), Rs, [[]]).
law((case(other,X-42),call_residue_vars(copy_term(X,Y,G),Rs),
     G==[was(Y,42)], \+get_attr(X,added,_), \+attvar(Y)), Rs, [[]]).
law((case(twice,X),call_residue_vars(frozen(X,F),Rs),F==first(X)), Rs, [[]]).
law((dif(A,B), C = [D|D], A = [D|E], B = [C|D], D = [E|E]), ok, [ok]).

% A selective copy renames the requested variables once. Acyclic parts
% disjoint from them remain shared, including parts with other attributes.
law(( T = box(A), copy_term([X], pair(X,T), [Y], pair(Y,U)),
      X \== Y, same_term(T,U), U = box(B), A == B ), ok, [ok]).
law(( T = box(X), copy_term([X], pair(T,T), [Y], pair(U,V)),
      X \== Y, \+ same_term(T,U), same_term(U,V), U = box(Y) ), ok, [ok]).
law(( T = box(A), freeze(A,unreached), freeze(X,unreached),
      copy_term([X], pair(X,T), [Y], pair(Y,U)), X \== Y, attvar(Y), same_term(T,U),
      copy_term_nat([X], pair(X,T), [Z], pair(Z,W)), X \== Z, \+ attvar(Z),
      same_term(T,W), attvar(A) ), ok, [ok]).
law(( T = node(T,X,A), copy_term([X], T, [Y], U),
      U = node(U,Y,B), X \== Y, A == B ), ok, [ok]).

:- initialization(( check_laws(attribute_goals), halt )).
