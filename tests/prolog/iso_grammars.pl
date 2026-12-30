% The grammars of ISO/IEC TS 13211-3 in the iso profile. The text is plain
% ISO Prolog, so other systems can run it as well.
:- include('iso_cases.pl').

:- discontiguous(case/4).
:- dynamic(added//1).
:- dynamic([kept//0, looks//0, shown//1]).
:- discontiguous(split//1).
:- multifile(shared//0).

% 6.2.1. Rules stand among the clauses of a text. The standard has this grammar
% as an example.
sentence --> noun_phrase, verb_phrase.
verb_phrase --> verb.
noun_phrase --> article, noun.
noun_phrase --> article, adjective, noun.
article --> [the].
adjective --> [nice].
noun --> [dog].
noun --> [cat].
verb --> [runs].
verb --> [barks].
verb --> [bites].

case('6.2.1', phrase(sentence, [the,dog,runs]), x, [x]).
case('6.2.1', phrase(sentence, [the,nice,cat,barks]), x, [x]).
case('6.2.1', phrase(sentence, [the,dog]), x, []).
case('6.2.1', phrase(sentence, [the,X,Y]), X-Y,
     [dog-runs, dog-barks, dog-bites, cat-runs, cat-barks, cat-bites]).

% 7.13.1. A body can be empty, and a head can have arguments.
nothing --> [].
pair(X, Y) --> [X], [Y].
some([]) --> [].
some([X|Xs]) --> [X], some(Xs).
case('7.13.1', phrase(nothing, L), L, [[]]).
case('7.13.1', phrase(pair(X,Y), [a,b]), X-Y, [a-b]).
case('7.13.1', phrase((some(Xs), [c], some(Ys)), [a,c,b,c]), Xs-Ys, [[a]-[b,c], [a,c,b]-[]]).

% 7.13.2. A semicontext is put before what remains.
word_next, [word] --> [].
next(X), [X] --> [X].
swaps, [Y,X] --> [X,Y].
plain, [] --> [a].
case('7.13.2', phrase(word_next, L, R), L-R, [R0-[word|R0]]).
case('7.13.2', phrase(word_next, _), x, []).
case('7.13.2', phrase((next(X), [Y]), [a]), X-Y, [a-a]).
case('7.13.2', phrase(next(X), [a,b], R), X-R, [a-[a,b]]).
case('7.13.2', phrase(next(_), [a]), x, []).
case('7.13.2', phrase((swaps, some(Xs)), [a,b,c]), Xs, [[b,a,c]]).
case('7.13.2', phrase(plain, L), L, [[a]]).

% 7.13.3, 7.4.2. Name//Arity in a directive stands for Name/Arity+2.
split(a) --> [a].
between.
split(b) --> [b].
shared --> [s].
case('7.4.2', phrase(split(X), [b]), X, [b]).
case('7.13.3', phrase(added(_), _), x, []).
case('7.13.3', (assertz(added(a, [a|S], S)), phrase(added(X), L), retract(added(a,_,_))), X-L, [a-[a]]).
case('7.4.2', phrase(shared, L), L, [[s]]).

% 7.5.1. A rule and a clause can define the same predicate.
mixed --> [a].
mixed([b|S], S).
case('7.5.1', phrase(mixed, L), L, [[a],[b]]).

% 7.14.1, 7.14.2. The empty and any other terminal sequence.
case('7.14.1', phrase([], L), L, [[]]).
case('7.14.1', phrase([], L, R), L-R, [S-S]).
case('7.14.2', phrase([a,X], [Y,b|R], R), X-Y, [b-a]).
case('7.14.2', phrase([a], [b]), x, []).
case('7.14.2', phrase([f(X),X], [f(a),Y]), X-Y, [a-a]).

% 7.14.3, 7.14.4, 7.14.6. Concatenation and both forms of alternative.
bar --> ([a] | [b]).
low --> [a] | [b], [c].
case('7.14.3', phrase(([a],[],[b]), L), L, [[a,b]]).
case('7.14.3', phrase((([a],[b]),[c]), L), L, [[a,b,c]]).
case('7.14.4', phrase(([a] ; [b]), L), L, [[a],[b]]).
case('7.14.4', phrase(([a] ; [a]), L), L, [[a],[a]]).
case('7.14.4', phrase((([a] ; []), [b]), L), L, [[a,b],[b]]).
case('7.14.6', phrase(([a] | [b]), L), L, [[a],[b]]).
case('7.14.6', phrase('|'([a],[b]), [b]), x, [x]).
case('7.14.6', phrase(bar, L), L, [[a],[b]]).
case('7.14.6', phrase(low, L), L, [[a],[b,c]]).
case('7.14.6', findall(P-T, current_op(P,T,'|'), L), L, [[1105-xfy]]).
case('7.14.6', (Term = (a | b ; c --> d), Term = (H --> d)), H, [(a | (b ; c))]).

% 7.14.5, 7.14.12. The first answer of the condition decides.
choice(X) --> ( [1] -> {X = one} ; [_] -> {X = other} ; {X = none} ).
if_only --> ( [a] -> [b] ).
case('7.14.5', phrase((([1];[2]) -> [3] ; [4]), L), L, [[1,3]]).
case('7.14.5', phrase((([1];[2]) -> [3] ; [4]), [2,3]), x, [x]).
case('7.14.5', phrase((([1];[2]) -> [3] ; [4]), [4]), x, [x]).
case('7.14.5', phrase((([1];[2]) -> [3] ; [4]), [_]), x, []).
case('7.14.5', phrase((([] ; [a]) -> [b] ; [c]), [a,b]), x, []).
case('7.14.5', (member_of(L, [[1],[2],[]]), phrase(choice(X), L)), X, [one,other,none]).
case('7.14.12', phrase(if_only, L), L, [[a,b]]).
case('7.14.12', phrase(if_only, [b]), x, []).

% 7.14.7. A goal consumes nothing. A cut in it cuts the rule.
number_of(X) --> [X], {X > 1}.
first(X) --> {!}, [X].
first(z) --> [_], [_].
case('7.14.7', phrase(number_of(X), [2]), X, [2]).
case('7.14.7', phrase(number_of(_), [1]), x, []).
case('7.14.7', phrase({true}, no_list, S), S, [no_list]).
case('7.14.7', phrase(({member_of(X, [a,b])}, [X]), L), L, [[a],[b]]).
case('7.14.7', phrase(first(X), [a]), X, [a]).
case('7.14.7', phrase(first(_), [a,b]), x, []).
case('7.14.7', phrase(({!,fail} ; []), _), x, []).

% 7.14.8, 7.14.9. A closure with two more arguments, and a body.
atom_text(Atom, S0, S) :- atom_chars(Atom, Cs), joined(Cs, S, S0).
at_end([], []).
case('7.14.8', phrase((call(atom_text(ab)), [c]), L), L, [[a,b,c]]).
case('7.14.8', phrase(([a], call(at_end)), [a]), x, [x]).
case('7.14.8', phrase(call(at_end), [a]), x, []).
case('7.14.8', phrase(call(pair, X, Y), [a,b]), X-Y, [a-b]).
case('7.14.9', phrase(phrase(([a] ; [b])), L), L, [[a],[b]]).
case('7.14.9', phrase((phrase(([a],[b])), [c]), L), L, [[a,b,c]]).

% 7.14.10. A cut belongs to its rule and stays inside of phrase//1 and call//1.
commits(a) --> [], !.
commits(b) --> [].
nested(a) --> phrase(!).
nested(b) --> [].
called(a) --> call(cuts).
called(b) --> [].
cuts(S, S) :- !.
short --> [a], !.
short --> [_], [_].
case('7.14.10', phrase(!, L), L, [[]]).
case('7.14.10', phrase(!, L, R), L-R, [S-S]).
case('7.14.10', phrase(commits(X), []), X, [a]).
case('7.14.10', phrase(nested(X), []), X, [a,b]).
case('7.14.10', phrase(called(X), []), X, [a,b]).
case('7.14.10', (member_of(X, [1,2]), phrase(!, [])), X, [1,2]).
case('7.14.10', phrase((([a];[b]), !), L), L, [[a]]).

% 7.14.11. Negation consumes nothing and binds nothing.
not_a(X) --> \+ [a], [X].
case('7.14.11', phrase(not_a(X), [b]), X, [b]).
case('7.14.11', phrase(not_a(_), [a]), x, []).
case('7.14.11', phrase((\+ [X], [_]), [a]), X, []).
case('7.14.11', phrase((\+ ([a],[b]), [a]), [a]), x, [x]).
case('7.14.11', phrase(([a], \+ 1), []), x, []).
case('7.14.11', phrase(([a], \+ 1 ; []), []), x, [x]).
case('7.14.11', phrase(\+ 1, _), x, raises(type_error(callable,1))).

% 7.13.4. What is missing is named by its predicate.
calls_missing --> missing(a).
case('7.13.4', phrase(calls_missing, _), x, raises(existence_error(procedure, missing/3))).
case('7.13.4', phrase(missing, _), x, raises(existence_error(procedure, missing/2))).

% 5.5.13. Constructs of other systems are nonterminals.
case('5.5.13', phrase('*->'([a],[b]), _), x, raises(existence_error(procedure, ('*->')/4))).
case('5.5.13', phrase(':'(m,a), _), x, raises(existence_error(procedure, ':'/4))).
case('5.5.13', phrase({}, _), x, raises(existence_error(procedure, {}/2))).

% 7.4.4. The forms of a grammar are no procedures of the program.
case('7.4.4', asserta((a --> b)), x, raises(permission_error(modify, static_procedure, (-->)/2))).
case('7.4.4', clause((a --> b), _), x, raises(permission_error(access, private_procedure, (-->)/2))).
case('7.4.4', call((a --> b)), x, raises(existence_error(procedure, (-->)/2))).
case('7.4.4', assertz(phrase(a, b)), x, raises(permission_error(modify, static_procedure, phrase/2))).
case('7.4.4', abolish(phrase/3), x, raises(permission_error(modify, static_procedure, phrase/3))).
case('7.4.4', current_predicate(phrase/_), x, []).

% 8.18.1.1. Shorter retries, and an end that is compared after the last cut.
case('8.18.1.1', phrase(some(Xs), [a,b], R), Xs-R, [[]-[a,b], [a]-[b], [a,b]-[]]).
case('8.18.1.1', phrase(some([X,Y]), L), L, [[X,Y]]).
case('8.18.1.1', phrase(short, [a,b]), x, []).
case('8.18.1.1', phrase(short, [c,b]), x, [x]).
case('8.18.1.1', (B = [a], phrase((B, [b]), L)), L, [[a,b]]).
case('8.18.1.1', phrase((B, [b]), _), B, raises(instantiation_error)).
case('8.18.1.1', phrase(({B = [a]}, B), L), L, [[a]]).

% A body that contains itself has no expansion.
case('8.18.1.1', (X = (a,X), phrase(X, _)), x, raises(representation_error(_))).
case('8.18.1.1', (X = (a;X), phrase(X, _)), x, raises(representation_error(_))).
case('8.18.1.1', (X = [a|X], phrase(X, _)), x, raises(type_error(list, _))).

% 8.18.1.3. The errors of a body.
case('8.18.1.3a', phrase(_, []), x, raises(instantiation_error)).
case('8.18.1.3a', phrase(_, [], _), x, raises(instantiation_error)).
case('8.18.1.3b', phrase(1, _), x, raises(type_error(callable, 1))).
case('8.18.1.3b', phrase(([a],1), _), x, raises(type_error(callable, 1))).
case('8.18.1.3b', phrase(({fail},1), _), x, raises(type_error(callable, 1))).
case('8.18.1.3c', phrase([a|_], _), x, raises(instantiation_error)).
case('8.18.1.3c', phrase([a|L], L), x, raises(instantiation_error)).
case('8.18.1.3c', phrase(({L = []}, [a|L]), [a]), x, raises(instantiation_error)).
case('8.18.1.3c', (L = [], phrase([a|L], [a])), x, [x]).
case('8.18.1.3d', phrase([a|b], _), x, raises(type_error(list, [a|b]))).
case('8.18.1.3e', phrase({fail,1}, _), x, raises(type_error(callable, ((fail,1), _)))).
case('8.18.1.3e', phrase(([a],{1}), []), x, raises(type_error(callable, (_,_)))).
% Item f concerns systems without \+ or a single ->. Items g and h are up to the
% system. The iso profile takes any two terms.
case('8.18.1.3f', phrase(\+ [a], []), x, [x]).
case('8.18.1.3f', phrase(([a] -> [b]), L), L, [[a,b]]).
case('8.18.1.3g', phrase([], no_list), x, []).
case('8.18.1.3g', phrase([], [a|no_list]), x, []).
case('8.18.1.3h', phrase([], L, no_list), L, [no_list]).
case('8.18.1.3h', phrase([], L, [a|no_list]), L, [[a|no_list]]).

% 7.13.5, 7.13.6. The clauses that rules and constructs become.
kept --> [a], {b}, !, \+ c, call(d), phrase(e), X, f(X).
looks, [x] --> [y].
shown(X) --> ( [a] -> {X} ; b | [] ).
case('7.13.6', clause(kept(S0,S), B), S0-S-B,
     [S0-S-(S0 = [a|S1], (b, S1 = S2), (!, S2 = S3), (\+ c(S3,_), S3 = S4), call(d,S4,S5),
            phrase(e,S5,S6), phrase(X,S6,S7), f(X,S7,S))]).
case('7.13.5', clause(looks(S0,S), B), S0-S-B, [S0-S-(S0 = [y|S1], S = [x|S1])]).
case('7.13.6', clause(shown(X,S0,S), B), X-S0-S-B,
     [X-S0-S-((S0 = [a|S1] -> call(X), S1 = S ; b(S0,S)) ; S0 = S)]).

:- initialization(check_cases('ISO/IEC TS 13211-3')).
