% What a program can name has no largest size: the number of arguments, of columns and of
% digits, a position, a key or a measure. A number that is larger than all there is means
% nothing is there, everything, or no bound.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- dynamic broad/100000, counted/1.

huge(N) :- N is 2**70.

% ---- Arguments --------------------------------------------------------

wide(N, T) :- functor(T, broad, N).
law((wide(100000, T), functor(T, F, N), arg(N, T, last), T =.. L, length(L, M), last(L, X)), [F,N,M,X], [[broad,100000,100001,last]]).
law((wide(100000, T), copy_term(T, C), T =@= C, T \== C, term_variables(T, Vs), length(Vs, N)), N, [100000]).
law((numlist(1, 70000, Ns), T =.. [f|Ns], format(string(S), "~q", [T]), term_string(R, S), R == T), x, [x]).
law((length(As, 100000), last(As, A), H =.. [broad|As], assertz((H :- A = found)),
     wide(100000, G), call(G), arg(100000, G, X), clause(G, B)), X-B, [found-(found=found)]).
law((wide(99999, G), call(G, X)), X, [found]).
law((wide(100000, G), retract((G :- _)), \+ call(G)), x, [x]).
law((huge(N), arg(N, f(a), _)), x, []).
law(current_prolog_flag(max_arity, N), N, [unbounded]).

% Goal arguments can stand anywhere among many.
many(T) :- arg(70, T, G), arg(1, T, X), call(G, X).
:- functor(T, spread, 70), T =.. [_|As], maplist(=(?), Front), length(Front, 69), append(Front, [1], As), meta_predicate(T).
:- functor(T, spread, 70), assertz((T :- many(T))).
law((functor(T, spread, 70), arg(70, T, atom_length(abc)), call(T), arg(1, T, N)), N, [3]).
law((functor(T, spread, 70), predicate_property(T, meta_predicate(M)), arg(69, M, A), arg(70, M, B)), A-B, [(?)-1]).

% ---- Texts ------------------------------------------------------------

law((format(atom(A), "a~2000000|b", []), atom_length(A, N), sub_atom(A, _, 1, 0, B)), N-B, [2000001-b]).
law((format(atom(A), "~*c", [3000000, 0'x]), atom_length(A, N)), N, [3000000]).
law((format(atom(A), "~`-t~1500000|", []), atom_length(A, N)), N, [1500000]).
law((format(atom(A), "~1500000d", [7]), atom_length(A, N), sub_atom(A, 0, 3, _, B), sub_atom(A, _, 2, 0, C)), [N,B,C], [[1500002,'0.0','07']]).
law((format(atom(A), "~2000f", [0.1]), atom_length(A, N), sub_atom(A, 0, 20, _, B), sub_atom(A, _, 3, 0, C)), [N,B,C],
    [[2002,'0.100000000000000005','000']]).
law((format(atom(A), "~2000e", [0.1]), atom_length(A, N), sub_atom(A, _, 6, 0, C)), N-C, [2006-'00e-01']).
law((format(atom(A), "~2000g", [0.5])), A, ['0.5']).
law((huge(N), sub_atom(abc, N, _, _, _)), x, []).
law((huge(N), atom_length(abc, N)), x, []).

% ---- Lists, terms and counters ----------------------------------------

law((huge(N), nth0(N, [a,b], _)), x, []).
law((huge(N), nth1(N, [a,b], _)), x, []).
law((huge(N), length([a], N)), x, []).
law((huge(N), dict_create(D, t, [N-a, b-1]), get_dict(N, D, V), dict_pairs(D, _, Ps), length(Ps, M)), V-M, [a-2]).
law((huge(N), D = _{b:1}, put_dict(N, D, x, E), get_dict(N, E, V)), V, [x]).
law((huge(N), numbervars(f(X,Y), N, End), X = '$VAR'(X1), Y = '$VAR'(Y1), D1 is X1-N, D2 is Y1-N, D3 is End-N), [D1,D2,D3], [[0,1,2]]).
law((N is 2**63-1, T = f(_,_), numbervars(T, N, End), D is End-2**63), D, [1]).
law((huge(N), flag(size_test, Old, N), flag(size_test, V, V+1), flag(size_test, W, 0), D is W-V), Old-D, [0-1]).
law((flag(size_test, _, 9223372036854775807), forall(between(1, 3, _), flag(size_test, V, V+1)), flag(size_test, W, 0), D is W-2**63), D, [2]).
law((huge(N), T = f(a), \+ setarg(N, T, b)), T, [f(a)]).
law((huge(N), call_with_inference_limit(true, N, R)), R, [!]).
law((huge(N), term_hash(f(a), N, N, H), term_hash(f(a), G), H >= 0, G >= 0), x, [x]).
law((huge(N), with_output_to(string(S), write_term([1,2,3,4,5,6,7,8,9,10,11,12], [max_depth(N)]))), S, ["[1,2,3,4,5,6,7,8,9,10,11,12]"]).
law((huge(N), catch(op(N, xfx, sizes_op), error(E, _), true)), E, [domain_error(operator_priority, N)]) :- huge(N).
law((huge(N), open_null_stream(S), catch(call_with_time_limit(0.05, tab(S, N)), E, true), close(S)), E, [time_limit_exceeded]).
law((N is 3*10^6+1, open_null_stream(S), call_with_time_limit(60, tab(S, N)), character_count(S, C), close(S)), C, [3000001]).

% ---- Nesting ----------------------------------------------------------

:- dynamic lx/2, chained/1.
left_nested(0, B, B) :- !.
left_nested(N, B0, B) :- M is N-1, left_nested(M, (B0, [N]), B).
law((left_nested(40000, [z], B), dcg_translate_rule((lx --> B), C), assertz(C), numlist(1, 40000, L0), reverse(L0, L1),
     phrase(lx, [z|L1])), x, [x]).
law((length(Ts, 20001), foldl([_,T0,\+ T0]>>true, Ts, [z], T), phrase(T, [y], [y])), x, [x]).
law((X = (X, b), dcg_translate_rule((q --> X), _)), x, raises(representation_error(cyclic_term))).

% Each file of the chain asks for the next one before its own fact.
link(Dir, I, File) :- atomic_list_concat([Dir, /, link, I, '.pl'], File).
chain_of_files(N, Dir, First) :-
    tmp_file(chain, Dir), make_directory(Dir), link(Dir, 1, First),
    forall(between(1, N, I),
           ( J is I+1, link(Dir, I, File), link(Dir, J, Next), open(File, write, S),
             ( I < N -> format(S, ":- include(~q).~n", [Next]) ; true ), format(S, "chained(~d).~n", [I]), close(S) )).
law((chain_of_files(600, Dir, First), load_files(First, []), findall(I, chained(I), Is), length(Is, N), Is = [A|_],
     forall(between(1, 600, K), ( link(Dir, K, F), delete_file(F) )), delete_directory(Dir)), N-A, [600-600]).

:- initialization((check_laws('sizes without a limit'), halt)).
