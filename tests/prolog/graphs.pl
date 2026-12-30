% Terms as automata, the least automaton and the least term with the same
% meaning, and the comparison that names what it rests on.
:- use_module(laws).
:- discontiguous law/3.

% A different presentation of the same regular tree has the same key.
% Sharing of variables is significant, even across a cycle.
law((A = a(A), B = a(a(B)), variant_sha1(A,H), variant_sha1(B,H),
     variant_sha1(x(A),J), variant_sha1(x(B),J), atom_length(H,40), H \== J), x, [x]).
law((V = f(X,V,X), W = f(Y,f(Y,W,Y),Y), U = f(_,U,_),
     variant_sha1(V,H), variant_sha1(W,H), variant_sha1(U,J), H \== J,
     var(X), var(Y), X \== Y), x, [x]).
law((variant_sha1(X,H), variant_sha1('$variable'(0),J), var(X), H \== J), x, [x]).
law((dif(X,ban), catch(variant_sha1(x(X),_), error(type_error(free_of_attvar,T),_), true),
     nonvar(T), T = x(Y), var(Y), attvar(X)), x, [x]).

% An automaton gives the term that it describes.
law(term_automaton(T, automaton(f(2,3), g(4), g(4), a)), T, [f(g(a),g(a))]).
law(term_automaton(T, [f(2)|x]), T, [f(x)]).
law(term_automaton(T, foo(X, f(1))), T-X, [X-X]).
law(term_automaton(T, foo("text")), T, ["text"]).
law((term_automaton(T, foo(f(1,2), a)), T = f(S,_), S == T), x, [x]).
law((term_automaton(T, foo(f(2,2), g(3), a)), T = f(X,Y), same_term(X, Y)), x, [x]).
law((term_automaton(T, foo(f(2,3), g(4), g(4), a)), T = f(X,Y), \+ same_term(X, Y)), x, [x]).
law(term_automaton(f(P,Q), foo(f(2,3), a, g(2))), P-Q, [a-g(a)]).
law(term_automaton(f(b,_), foo(f(2,3), a, g(2))), x, []).
law((compound_name_arguments(Z, z, []), term_automaton(T, foo(f(2),Z)), T == f(Z)), x, [x]).
law((put_attr(V, k, 1), term_automaton(T, foo(f(2,2),V)), T = f(X,Y), X == V, Y == V), x, [x]).
law((set_prolog_flag(occurs_check, true), term_automaton(T, foo(f(1))), set_prolog_flag(occurs_check, false), T = f(S), S == T),
    x, [x]).
law(term_automaton(_, a), x, raises(type_error(compound, a))).
law((compound_name_arguments(Z, foo, []), term_automaton(_, Z)), x, raises(domain_error(automaton, foo()))).
law(term_automaton(_, foo(f(3),a)), x, raises(existence_error(state, 3))).
law(term_automaton(_, foo(f(0),a)), x, raises(existence_error(state, 0))).
law(term_automaton(_, foo(a,f(7))), x, raises(existence_error(state, 7))).
law(term_automaton(_, foo(f(b),a)), x, raises(type_error(integer, b))).
law(term_automaton(_, foo(f(_),a)), x, raises(instantiation_error)).
law(term_automaton(_, foo(f(g(1)),a)), x, raises(type_error(integer, g(1)))).

% The least automaton, and what became of each state.
law(automaton_minimal(automaton(f(2,3), g(1), g(1), a, h(4)), M, P), M-P,
    [automaton(f(2,2), g(1))-map(1,2,2,0,0)]).
law(automaton_minimal(foo(f(2),f(3),f(1)), M, P), M-P, [automaton(f(1))-map(1,1,1)]).
law(automaton_minimal(foo(f(1),f(1)), M, P), M-P, [automaton(f(1))-map(1,1)]).
law(automaton_minimal(foo(f(2),f(3),g(1)), M, P), M-P, [automaton(f(2),f(3),g(1))-map(1,2,3)]).
law(automaton_minimal(foo(f(2,3),X,X), M), M, [automaton(f(2,2),X)]).
law(automaton_minimal(foo(f(2,3),X,Y), M), M, [automaton(f(2,3),X,Y)]).
law(automaton_minimal(foo(f(2,3,4,5),1,1.0,0.0,-0.0), M), M, [automaton(f(2,3,4,5),1,1.0,0.0,-0.0)]).
law(automaton_minimal(foo(f(2,3,4,5),"a",a,"a",a), M), M, [automaton(f(2,3,2,3),"a",a)]).
law(automaton_minimal(foo(f(3,2),g(4),h(5),a,b), M, P), M-P, [automaton(f(2,3),h(4),g(5),b,a)-map(1,3,2,5,4)]).
law(automaton_minimal(foo(f(2,3,4),g(5),g(6),g(7),h(5),h(6),k(7)), M, P), M-P,
    [automaton(f(2,2,4),g(3),h(3),g(5),k(5))-map(1,2,2,4,3,3,5)]).
law(automaton_minimal(foo(a), M, P), M-P, [automaton(a)-map(1)]).
law(automaton_minimal(foo(f(2,3),a,a), bar(_,_)), x, []).
law(automaton_minimal(foo(f(2,3),a,a), _, map(_,K,K)), K, [2]).
law(automaton_minimal(a, _), x, raises(type_error(compound, a))).
law(automaton_minimal(_, _, _), x, raises(instantiation_error)).
law(automaton_minimal(foo(a,f(b)), _, _), x, raises(type_error(integer, b))).

% A ring of N states f, where the ones in Marks are g: it is least unless the
% marks repeat.
ring(N, Marks, Automaton) :-
    numlist(1, N, L), maplist(ring_state(N, Marks), L, States), compound_name_arguments(Automaton, ring, States).
ring_state(N, Marks, I, State) :- J is I mod N + 1, ( memberchk(I, Marks) -> State = g(J) ; State = f(J) ).
size(Automaton, Size) :- automaton_minimal(Automaton, M), compound_name_arity(M, _, Size).
law((ring(300, [], A), size(A, N)), N, [1]).
law((ring(300, [7], A), size(A, N)), N, [300]).
law((ring(300, [7,107,207], A), size(A, N)), N, [100]).
law((ring(300, [7,107,206], A), size(A, N)), N, [300]).
law((ring(64, [1,2,4,33,34,36], A), size(A, N)), N, [32]).

% The order of two terms, unless a variable or a cycle has a say in it.
law(partial_compare(O, f(a,1), f(a,2)), O, [<]).
law(partial_compare(O, f(a,X), f(a,b)), O, [undecided(X,b)]).
law(partial_compare(O, f(X,1), f(X,2)), O, [<]).
law(partial_compare(O, f(X,1), f(Y,2)), O, [undecided(X,Y)]).
law(partial_compare(O, f(_,1), g(_,2)), O, [<]).
law(partial_compare(O, f(_), g(_,_)), O, [<]).
law(partial_compare(O, f(g(X,Y),1), f(g(X,Z),2)), O, [undecided(Y,Z)]).
law(partial_compare(O, [1], [1|X]), O, [undecided([],X)]).
law(partial_compare(O, _, f(1)), O, [undecided(_,f(1))]).
law((member(A-B, [1-1.0, 2-1, "a"-a, a-f(_), f(_)-"a", x-x, _-_]), partial_compare(O, A, B)), O,
    [>, >, <, <, >, =, undecided(_,_)]).
law(partial_compare(<, a, b), x, [x]).
law(partial_compare(>, a, b), x, []).
law(partial_compare(undecided(b,_), X, b), X, [b]).
law(partial_compare(incomparable(_,_), a, b), x, []).
law((member(O, [foo, 1, @<, "<", undecided(_)]), catch(partial_compare(O, a, b), error(E, _), true)), E,
    [domain_error(partial_order,foo), domain_error(partial_order,1), domain_error(partial_order,@<),
     domain_error(partial_order,"<"), domain_error(partial_order,undecided(_))]).
law((put_attr(V, k, 1), partial_compare(O, V, 1), O = undecided(W, 1), V == W), x, [x]).
law((X = f(X), Y = f(f(Y)), partial_compare(O, X, Y)), O, [=]).
law((X = f(X), partial_compare(O, X, f(a))), O, [>]).
law((X = f(X,1), Y = f(Y,2), partial_compare(O, X, Y), O = incomparable(A,B), A == X, B == Y), x, [x]).
law((X = f(1,X), Y = f(2,Y), partial_compare(O, X, Y)), O, [<]).
law((X = f(A,X), Y = f(B,Y), partial_compare(O, X, Y)), O, [undecided(A,B)]).
law((A = s(B,0), B = s(A,1), partial_compare(O, A, B), O = incomparable(P,Q), P == A, Q == B), x, [x]).

nested(0, T, T) :- !.
nested(N, T0, T) :- N1 is N-1, nested(N1, f(T0,1), T).
shared(0, T, T) :- !.
shared(N, T0, T) :- N1 is N-1, shared(N1, f(T0,T0), T).
law((numlist(1, 20000, L), append(L, [_], L1), append(L, [z], L2), partial_compare(O, L1, L2)), O, [undecided(_,z)]).
law((nested(20000, _, A), nested(20000, z, B), partial_compare(O, A, B)), O, [undecided(_,z)]).
law((shared(200, a, A), shared(200, a, B), partial_compare(O, x(A,1), x(B,_))), O, [undecided(1,_)]).
law((shared(200, p(_), A), shared(200, p(_), B), partial_compare(O, A, B)), O, [undecided(_,_)]).

% A hash of a finite term takes time in proportion to its parts, and a shared part counts once.
shared(0, a) :- !.
shared(N, f(X, X)) :- M is N-1, shared(M, X).
unshared(0, a) :- !.
unshared(N, f(X, Y)) :- M is N-1, unshared(M, X), unshared(M, Y).
law(( shared(12, X), unshared(12, Y), variant_sha1(X, H1), variant_sha1(Y, H2), ( H1 == H2 -> R = same ; R = other ) ), R, [same]).
law(( member(X-Y, [f(A, B)-f(B, A), f(A, A)-f(A, B), "a"-a, 1-1.0, 0.0-(-0.0), []-'[]', 1r3-2r6, [1,2]-[1,2|_], k(f(A, B), A)-k(f(B, A), B)]),
      variant_sha1(X, H1), variant_sha1(Y, H2), ( H1 == H2 -> R = same ; R = other ) ), R,
    [same, other, other, other, other, other, same, other, same]).
law(( numlist(1, 200000, L), variant_sha1(L, H), atom_length(H, N) ), N, [40]).

:- initialization(( check_laws(graphs), halt )).
