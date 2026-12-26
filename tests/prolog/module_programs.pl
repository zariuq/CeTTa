% Small complete programs made of several modules, each with a result that is known beforehand.
:- use_module(laws).
:- use_module(library(aggregate)).
:- use_module(library(apply)).
:- use_module(library(assoc)).
:- use_module(library(lists)).
:- use_module(library(yall)).
:- discontiguous law/3, source/2.

% The files of the programs are written here as lines. A law loads those that it needs.
:- dynamic place/1.
written :-
    tmp_file(parts, D), make_directory(D), assertz(place(D)),
    forall(source(Name, Lines), written(Name, Lines)).
written(Name, Lines) :-
    path(Name, Path),
    setup_call_cleanup(open(Path, write, S),
                       forall(member(L, Lines), format(S, "~w~n", [L])), close(S)).
path(Name, Path) :- place(D), atomic_list_concat([D, /, Name, '.pl'], Path).
removed :-
    forall(source(Name, _), ( path(Name, Path), delete_file(Path) )),
    place(D), delete_directory(D).
:- at_halt(removed).
loaded(Name) :- path(Name, Path), load_files(Path, [imports([])]).
outcome(Goal, O) :- catch(( call(Goal) -> O = yes ; O = no ), error(E, _), O = E).
% A shop that knows no currency and no discounts: the program says what its money is
% called, and modules of their own add discounts.
source(shop, [
    ":- module(shop, [bill/2]).",
    ":- multifile discount/3.",
    ":- dynamic discount/3.",
    "bill(Items, Text) :-",
    "    findall(P, ( member(N-Name, Items), price(Name, P0), P is N * P0 ), Ps),",
    "    sum_list(Ps, Sum),",
    "    reduced(Sum, Items, Total),",
    "    currency(C),",
    "    format(string(Text), \"~w ~w\", [Total, C]).",
    "reduced(Sum, Items, Total) :-",
    "    findall(D, discount(_, Items-Sum, D), Ds),",
    "    ( Ds == [] -> Total = Sum ; max_list(Ds, D), Total is Sum - D ).",
    "price(tea, 3).",
    "price(cake, 5)."]).
source(regulars, [
    ":- module(regulars, []).",
    ":- multifile shop:discount/3.",
    "shop:discount(regular, _-Sum, D) :- limit(L), Sum >= L, D is Sum // 10.",
    "limit(20)."]).
source(tea_week, [
    ":- module(tea_week, []).",
    ":- multifile shop:discount/3.",
    "shop:discount(tea, Items-_, D) :- member(N-tea, Items), limit(L), N > L, D is N - L.",
    "limit(2)."]).
currency(crowns).
law(( loaded(shop), shop:bill([2-tea, 1-cake], A), loaded(regulars), shop:bill([2-tea, 1-cake], B),
     shop:bill([3-tea, 5-cake], C), loaded(tea_week), shop:bill([9-tea], D),
     shop:bill([9-tea, 9-cake], E) ), [A, B, C, D, E],
    [["11 crowns", "11 crowns", "31 crowns", "20 crowns", "65 crowns"]]).
law(( member(M, [shop, regulars, tea_week]),
     findall(L, catch(M:limit(L), error(X, _), L = X), Ls) ), M-Ls,
    [shop-[existence_error(procedure, shop:limit/1)], regulars-[20], tea_week-[2]]).
law(( findall(N, clause(shop:discount(N, _, _), _), L), clause(shop:discount(tea, _, _), B0),
     ( B0 = M:B1 -> true ; M = none, B1 = B0 ), arg(1, B1, G) ), L-M-G,
    [[regular, tea]-tea_week-member(_-tea, _)]).

% Objects: a class is a module, an object a module that inherits from its class and keeps what it knows.
source(account, [
    ":- module(account, []).",
    "start(Self) :- retractall(Self:holds(_)), assertz(Self:holds(0)).",
    "put(Self, N) :- N > 0, retract(Self:holds(B)), B1 is B + N, assertz(Self:holds(B1)).",
    "take(Self, N) :-",
    "    Self:may_take(Self, N), retract(Self:holds(B)), B1 is B - N, assertz(Self:holds(B1)).",
    "may_take(Self, N) :- Self:holds(B), B >= N.",
    "told(Self, T) :- Self:holds(B), Self:kind(K), T = K-B.",
    "kind(plain)."]).
source(credit, [
    ":- module(credit, []).",
    "may_take(Self, N) :- Self:holds(B), Self:limit(L), B + L >= N.",
    "limit(100).",
    "kind(credit)."]).
new(Class, Object) :- set_module(Object:base(Class)), Object:start(Object).
does(Object, Message) :- Message =.. [Name|Args], Goal =.. [Name, Object|Args], once(Object:Goal).
law(( loaded(account), loaded(credit), set_module(credit:base(account)), new(account, a1),
     new(credit, a2), new(credit, a3), assertz(a3:limit(5)), findall(Object-O,
     ( member(Object, [a1, a2, a3]), does(Object, put(10)), outcome(does(Object, take(30)), O) ), Os),
     findall(T, ( member(Object, [a1, a2, a3]), does(Object, told(T)) ), Ts) ), Os-Ts,
    [[a1-no, a2-yes, a3-no]-[plain-10, credit- -20, credit-10]]).
law(( member(M, [a1, a2, a3, credit]), findall(P, ( member(P, [holds/1, limit/1, kind/1, start/1]),
     P = N/A, current_predicate(M:N/A) ), Ps) ), M-Ps,
    [a1-[holds/1, kind/1, start/1], a2-[holds/1, limit/1, kind/1, start/1],
     a3-[holds/1, limit/1, kind/1, start/1], credit-[limit/1, kind/1, start/1]]).
law(( member(O-H, [a1-kind(_), a2-kind(_), a2-put(_, _), a3-limit(_), a2-limit(_)]),
     ( predicate_property(O:H, imported_from(M)) -> true ; M = own ) ), O-M,
    [a1-account, a2-credit, a2-account, a3-own, a2-credit]).

% A program is run by an interpreter in a module of its own, two programs have the same names.
source(engine, [
    ":- module(engine, [proved/3]).",
    ":- meta_predicate proved(:, +, -).",
    "proved(M:G, Max, Steps) :- run(G, M, Max, Left), Steps is Max - Left.",
    "run(true, _, N, N) :- !.",
    "run(( A, B ), M, N0, N) :- !, run(A, M, N0, N1), run(B, M, N1, N).",
    "run(\\+ A, M, N, N) :- !, \\+ run(A, M, N, _).",
    "run(M:A, _, N0, N) :- !, run(A, M, N0, N).",
    "run(A, M, N, N) :- predicate_property(M:A, built_in), !, call(M:A).",
    "run(A, M, N0, N) :-",
    "    ( N0 =:= 0 -> throw(error(resource_error(steps), M:A)) ; N1 is N0 - 1 ),",
    "    ( predicate_property(M:A, imported_from(D)) -> true ; D = M ),",
    "    clause(D:A, B), run(B, D, N1, N)."]).
source(family, [
    ":- module(family, []).",
    ":- dynamic below/2, link/2, top/1.",
    "link(a, b). link(b, c). link(b, d). link(c, e).",
    "below(X, Y) :- link(X, Y).",
    "below(X, Y) :- link(X, Z), below(Z, Y).",
    "top(X) :- link(X, _), \\+ link(_, X)."]).
source(numbers, [
    ":- module(numbers, []).",
    ":- dynamic below/2, link/2, both/2.",
    "link(N, M) :- N < 5, M is N + 1.",
    "below(X, Y) :- link(X, Y).",
    "below(X, Y) :- link(X, Z), below(Z, Y).",
    "both(X, Y) :- family:below(a, X), below(3, Y)."]).
law(( loaded(engine), loaded(family), loaded(numbers),
     findall(Y-N, engine:proved(family:below(a, Y), 100, N), L) ), L, [[b-2, c-4, d-4, e-6]]).
law(( findall(Y-N, engine:proved(numbers:below(1, Y), 100, N), L) ), L, [[2-2, 3-4, 4-6, 5-8]]).
law(( findall(X-Y, engine:proved(numbers:both(X, Y), 100, _), L),
     engine:proved(family:top(T), 9, S) ), L-T-S, [[b-4, b-5, c-4, c-5, d-4, d-5, e-4, e-5]-a-2]).
law(( findall(Y, catch(engine:proved(numbers:below(1, Y), 4, _), error(resource_error(steps), W),
     Y = W), L) ), L, [[2, 3, numbers:below(3, _)]]).
% A search that knows nothing of its problem gets the goals that do. Both have helpers of the same
% names.
source(search, [
    ":- module(search, [found/4, best/3, repeated/4]).",
    ":- meta_predicate found(2, 1, +, -), best(2, +, -), repeated(+, 2, +, -).",
    "found(Next, Goal, Start, Path) :-",
    "    wide([[Start]], [Start], Next, Goal, Path0), turned(Path0, Path).",
    "wide([Path|_], _, _, Goal, Path) :- Path = [X|_], call(Goal, X), !.",
    "wide([Path|Paths], Seen0, Next, Goal, Found) :-",
    "    Path = [X|_],",
    "    findall(Y, ( call(Next, X, Y), \\+ member(Y, Seen0) ), Ys0), sort(Ys0, Ys),",
    "    findall([Y|Path], member(Y, Ys), New),",
    "    append(Ys, Seen0, Seen), append(Paths, New, Paths1),",
    "    wide(Paths1, Seen, Next, Goal, Found).",
    "best(Smaller, [X|Xs], Best) :- better(Xs, X, Smaller, Best).",
    "better([], Best, _, Best).",
    "better([X|Xs], B, Smaller, Best) :-",
    "    ( call(Smaller, X, B) -> better(Xs, X, Smaller, Best) ; better(Xs, B, Smaller, Best) ).",
    "repeated(0, _, X, X) :- !.",
    "repeated(N, Step, X0, X) :- call(Step, X0, X1), N1 is N - 1, repeated(N1, Step, X1, X).",
    "turned(Xs, Ys) :- reverse(Xs, Ys)."]).
source(crossing, [
    ":- module(crossing, [solution/1, member/2, better/2]).",
    ":- use_module(search, [found/4]).",
    "solution(Path) :- found(next, done, s(3, 3, left), Path).",
    "done(s(0, 0, right)).",
    "next(s(M, C, left), s(M1, C1, right)) :- boat(A-B), M1 is M - A, C1 is C - B, safe(M1, C1).",
    "next(s(M, C, right), s(M1, C1, left)) :- boat(A-B), M1 is M + A, C1 is C + B, safe(M1, C1).",
    "boat(X) :- member(X, [1-0, 2-0, 0-1, 0-2, 1-1]).",
    "safe(M, C) :-",
    "    better(0, M), better(0, C), better(M, 3), better(C, 3),",
    "    ( M =:= 0 ; M =:= 3 ; M =:= C ), !.",
    "better(A, B) :- A =< B.",
    "member(X, [X|_]).",
    "member(X, [_|T]) :- member(X, T)."]).
better(X, Y) :- X > Y.
law(( loaded(search), loaded(crossing), crossing:solution(P), length(P, N), last(P, L) ), N-L,
    [12-s(0, 0, right)]).
law(( member(G, [user:better, crossing:better, [X, Y]>>( X mod 5 < Y mod 5 )]),
     search:best(G, [3, 9, 2, 10], B) ), B, [10, 2, 10]).
law(( search:repeated(5, [X, Y]>>( Y is X * 2 ), 1, D), search:repeated(3, succ, 1, E),
     aggregate_all(count, search:repeated(3, crossing:next, s(3, 3, left), _), N) ), [D, E, N],
    [[32, 4, 15]]).
law(( member(G, [found(next, done, s(3, 3, left), _), best(worse, [1, 2], _)]),
     outcome(search:G, O) ), O,
    [existence_error(procedure, search:done/1), existence_error(procedure, search:worse/2)]).

% The two halves of a definition are in two modules, which import from each other.
source(evens, [
    ":- module(evens, [even/1]).",
    "even(0) :- !.",
    "even(N) :- N > 0, M is N - 1, odd(M)."]).
source(odds, [
    ":- module(odds, [odd/1]).",
    "odd(N) :- N > 0, M is N - 1, even(M)."]).
law(( loaded(evens), outcome(evens:even(0), A), outcome(evens:even(1), B), loaded(odds),
     evens:import(odds:odd/1), outcome(odds:odd(1), C), odds:import(evens:even/1),
     outcome(odds:odd(1), D), outcome(evens:even(10000), E),
     outcome(odds:odd(10000), F) ), [A, B, C, D, E, F],
    [[yes, existence_error(procedure, evens:odd/1), existence_error(procedure, odds:even/1), yes, yes,
     no]]).

% A name of the program that the module uses changes while the module is in use.
source(report, [
    ":- module(report, [lines/2]).",
    "lines(Xs, Ls) :- findall(L, ( member(X, Xs), line_of(X, L) ), Ls).",
    "line_of(X, L) :- heading(H), !, L = H-X.",
    "line_of(X, X)."]).
:- dynamic heading/1.
law(( loaded(report), report:lines([a, b], A), assertz(heading(h1)), report:lines([a, b], B),
     retract(heading(h1)), report:lines([a, b], C), asserta(heading(h2)),
     report:lines([a, b], D) ), [A, B, C, D], [[[a, b], [h1-a, h1-b], [a, b], [h2-a, h2-b]]]).
law(( assertz(report:heading(h3)), findall(H, heading(H), Hs), retract(report:heading(h2)),
     report:lines([a], L), retractall(heading(_)), report:lines([a], M) ), Hs-L-M,
    [[h2, h3]-[h3-a]-[a]]).

% Layers: each adds something to the predicate of the same name below it.
source(store, [
    ":- module(store, [get/2, set/2]).",
    ":- dynamic value/2.",
    "get(K, V) :- value(K, V).",
    "set(K, V) :- retractall(value(K, _)), assertz(value(K, V))."]).
source(counted, [
    ":- module(counted, [get/2, set/2, uses/2]).",
    ":- dynamic used/2.",
    "get(K, V) :- store:get(K, V), use(K).",
    "set(K, V) :- store:set(K, V), use(K).",
    "use(K) :- ( retract(used(K, N0)) -> true ; N0 = 0 ), N is N0 + 1, assertz(used(K, N)).",
    "uses(K, N) :- ( used(K, N0) -> N = N0 ; N = 0 )."]).
source(checked, [
    ":- module(checked, [get/2, set/2]).",
    "get(K, V) :- ( counted:get(K, V0) -> V = V0 ; throw(error(existence_error(key, K), _)) ).",
    "set(K, V) :- ( integer(V) -> counted:set(K, V) ; throw(error(type_error(integer, V), _)) )."]).
law(( loaded(store), loaded(counted), loaded(checked), user1:import(checked:get/2),
     user1:import(checked:set/2), outcome(user1:get(a, _), A), user1:set(a, 1), user1:set(a, 2),
     user1:get(a, V), outcome(user1:set(b, x), B), counted:uses(a, N), counted:uses(b, M),
     findall(K-W, store:value(K, W), L) ), [A, V, B, N, M, L],
    [[existence_error(key, a), 2, type_error(integer, x), 3, 0, [a-2]]]).

% Rules are translated into clauses of a module that is made for them, run there, and thrown away.
source(translator, [
    ":- module(translator, [accepts/3, forgotten/1]).",
    "accepts(Expression, Text, Module) :-",
    "    ( current_module(Module) -> true ; translated(Expression, Module) ),",
    "    atom_chars(Text, Cs), Module:from(start, Cs).",
    "translated(E, M) :- M:dynamic(from/2), rules(E, start, end, 0, _, M), assertz(M:from(end, [])).",
    "rules(A, S, E, N, N, M) :- atom(A), !, assertz((M:from(S, [A|T]) :- from(E, T))).",
    "rules(( A , B ), S, E, N0, N, M) :-",
    "    !, N1 is N0 + 1, rules(A, S, N1, N1, N2, M), rules(B, N1, E, N2, N, M).",
    "rules(( A ; B ), S, E, N0, N, M) :- !, rules(A, S, E, N0, N1, M), rules(B, S, E, N1, N, M).",
    "rules(*(A), S, E, N0, N, M) :-",
    "    N1 is N0 + 1,",
    "    assertz((M:from(S, T) :- from(N1, T))), assertz((M:from(N1, T) :- from(E, T))),",
    "    rules(A, N1, N1, N1, N, M).",
    "forgotten(M) :-",
    "    findall(H, predicate_property(M:H, dynamic), Hs), forall(member(H, Hs), retractall(M:H))."]).
law(( loaded(translator), member(T, ['', ab, abab, ac, aab, abcc, cc]),
     ( once(translator:accepts(( *(( a, b )) ; *(c) ), T, r1)) -> A = yes ; A = no ) ), T-A,
    raises(existence_error(procedure, translator:from/2))).
law(( member(T, [acb, ab, abb, accccb, bb]),
     ( once(translator:accepts(( a, *(c), b, ( b ; d ; *(b) ) ), T, r2)) -> A = yes ; A = no ) ), T-A,
    raises(existence_error(procedure, translator:from/2))).
law(( aggregate_all(count, r1:clause(from(_, _), _), N), translator:forgotten(r1),
     aggregate_all(count, r1:clause(from(_, _), _), N1),
     aggregate_all(count, r2:clause(from(_, _), _), N2) ), N-N1-N2, [8-0-11]).
% A language of rules: its signs come from the module that reads them, its facts from the program.
source(signs, [
    ":- module(signs, [op(700, xfx, is_a), op(990, xfx, if), op(950, xfy, and), holds/2, holds/1]).",
    ":- meta_predicate holds(:), holds(+, :).",
    "holds(G) :- holds(9, G).",
    "holds(N, M:(A and B)) :- !, holds(N, M:A), holds(N, M:B).",
    "holds(_, M:G) :- M:said(G).",
    "holds(N, M:G) :- N > 0, N1 is N - 1, M:said(G if B), holds(N1, M:B)."]).
source(animals, [
    ":- module(animals, []).",
    ":- use_module(signs).",
    "said(rex is_a dog).",
    "said(tom is_a cat).",
    "said(X is_a mammal if X is_a dog).",
    "said(X is_a mammal if X is_a cat).",
    "said(X is_a pet if X is_a mammal and X is_a tame).",
    "said(X is_a tame if X is_a dog).",
    "pets(L) :- findall(X, holds(X is_a pet), L).",
    "mammals(L) :- findall(X, holds(X is_a mammal), L)."]).
law(( loaded(signs), loaded(animals), animals:pets(P), animals:mammals(M) ), P-M, [[rex]-[rex, tom]]).

% Grammars that use parts of each other
source(words, [
    ":- module(words, [word//1, list_of//2, gap//0]).",
    ":- meta_predicate list_of(//, -, ?, ?).",
    "word(W) --> letters(Cs), { Cs = [_|_], atom_codes(W, Cs) }.",
    "letters([C|Cs]) --> [C], { code_type(C, alpha) }, !, letters(Cs).",
    "letters([]) --> [].",
    "gap --> \" \", !, gap.",
    "gap --> [].",
    "list_of(Part, [X|Xs]) --> call(Part, X), !, more(Part, Xs).",
    "list_of(_, []) --> [].",
    "more(Part, [X|Xs]) --> gap, \",\", gap, !, call(Part, X), more(Part, Xs).",
    "more(_, []) --> []."]).
source(calls, [
    ":- module(calls, [term//1]).",
    ":- use_module(words, [list_of//2, gap//0]).",
    "term(T) --> words:word(F), arguments(As), { T =.. [F|As] }.",
    "arguments(As) --> \"(\", !, gap, list_of(term, As), gap, closing.",
    "arguments([]) --> [].",
    "closing --> \")\", !.",
    "closing --> [C], { throw(expected(')', C)) }.",
    "word(_) --> { fail }."]).
law(( loaded(words), loaded(calls), member(S,
     ["f(a, g(b,c) , h)", "x", "f()", "f(a b)", "f(a,", "(a)", "f(a"]), string_codes(S, Cs),
     catch(( phrase(calls:term(T), Cs, R) -> atom_codes(A, R), O = T/A ; O = none ), Ball,
     O = Ball) ), S-O,
    ["f(a, g(b,c) , h)"-f(a, g(b, c), h)/'', "x"-x/'', "f()"-f/'', "f(a b)"-expected(')', 98),
     "f(a,"-none, "(a)"-none, "f(a"-none]).
law(( string_codes("ab ,cd,  ef.", Cs), phrase(words:list_of(words:word, Ws), Cs, R),
     atom_codes(A, R) ), Ws-A, [[ab, cd, ef]-('.')]).

% Questions about what is known in several modules
source(north, [
    ":- module(north, []).",
    "lives(ann, oslo, 30). lives(bo, bergen, 25). lives(cy, oslo, 41)."]).
source(south, [
    ":- module(south, []).",
    "lives(di, rome, 25). lives(ed, rome, 70). lives(flo, bari, 30)."]).
in(M, X, C, A) :- member(M, [north, south]), M:lives(X, C, A).
law(( loaded(north), loaded(south), setof(C-Xs, setof(X, A^in(M, X, C, A), Xs), L) ), M-L,
    [north-[bergen-[bo], oslo-[ann, cy]], south-[bari-[flo], rome-[di, ed]]]).
law(setof(A-X, M^C^in(M, X, C, A), L), L, [[25-bo, 25-di, 30-ann, 30-flo, 41-cy, 70-ed]]).
law(( bagof(X, north:lives(X, C, _), L) ), C-L, [bergen-[bo], oslo-[ann], oslo-[cy]]).
law(( bagof(X, C^(north:lives(X, C, A)), L), A < 41 ), A-L, [25-[bo], 30-[ann]]).
law(( bagof(X, north:(C^A^lives(X, C, A)), L) ), L, [[ann, bo, cy]]).
law(( member(M, [north, south]),
     aggregate_all(r(count, sum(A), max(A, X), min(A, X)), M:lives(X, _, A), R) ), R,
    [r(3, 96, max(41, cy), min(25, bo)), r(3, 125, max(70, ed), min(25, di))]).
law(( forall(in(_, _, _, A), A > 20),
     findall(X, ( in(_, X, C, A), forall(in(_, _, C, B), B =< A) ), L) ), L, [[bo, cy, ed, flo]]).

% Who wants to hear of a change says so with a goal of its own module.
source(bus, [
    ":- module(bus, [listen/2, tell/2, quiet/1]).",
    ":- meta_predicate listen(+, 1).",
    ":- dynamic hears/2.",
    "listen(Topic, Goal) :-",
    "    ( clause(hears(Topic, Goal), true) -> true ; assertz(hears(Topic, Goal)) ).",
    "tell(Topic, Event) :- forall(hears(Topic, Goal), catch(ignore(call(Goal, Event)), stop, true)).",
    "quiet(M) :- retractall(hears(_, M:_))."]).
source(tally, [
    ":- module(tally, [start/0, total/1]).",
    ":- dynamic seen/1, total/1.",
    "start :- retractall(total(_)), assertz(total(0)), bus:listen(sale, note), bus:listen(sale, note).",
    "note(N) :- N > 100, !, bus:tell(big, N), add(N).",
    "note(N) :- add(N).",
    "add(N) :- retract(total(T0)), T is T0 + N, assertz(total(T))."]).
source(alarm, [
    ":- module(alarm, [seen/1]).",
    ":- dynamic seen/1.",
    "start(Max) :- bus:listen(big, ring(Max)).",
    "ring(Max, N) :- N > Max, throw(stop).",
    "ring(_, N) :- assertz(seen(N)), bus:quiet(alarm)."]).
law(( maplist(loaded, [bus, tally, alarm]), tally:start, alarm:start(500),
     forall(member(N, [10, 600, 200, 300, 5]), bus:tell(sale, N)), tally:total(T),
     findall(N, alarm:seen(N), L), findall(W-G, bus:hears(W, G), Hs) ), T-L-Hs,
    raises(existence_error(procedure, bus:note/1))).

% What a module takes over from another one it can pass on, under the same name or a new one.
source(base_list, [
    ":- module(base_list, [first/2, rest/2, size/2]).",
    "first([X|_], X).",
    "rest([_|T], T).",
    "size(L, N) :- length(L, N)."]).
source(facade, [
    ":- module(facade, [second/2]).",
    ":- reexport(base_list, [first/2, size/2 as length_of]).",
    "second(L, X) :- base_list:rest(L, T), first(T, X)."]).
source(client, [
    ":- module(client, [all/2]).",
    ":- use_module(facade).",
    "all(L, [A, B, N]) :- first(L, A), second(L, B), length_of(L, N)."]).
law(( maplist(loaded, [base_list, facade, client]), client:all([x, y, z], L),
     module_property(facade, exports(Es)), msort(Es, E), outcome(client:size([], _), O) ), L-E-O,
    [[x, y, 3]-[first/2, length_of/2, second/2]-existence_error(procedure, client:size/2)]).
law(( member(P, [first(_, _), second(_, _)]), predicate_property(client:P, imported_from(M)) ), P-M,
    [first(_, _)-base_list, second(_, _)-facade]).
% Clauses that a module writes in a language of its own become ordinary ones while it is read.
source(functions, [
    ":- module(functions, [op(1150, xfx, :=)]).",
    ":- multifile user:term_expansion/2.",
    ":- dynamic user:term_expansion/2.",
    "user:term_expansion(( Head := Expression ), ( Goal :- Body, R is E )) :-",
    "    prolog_load_context(module, areas),",
    "    Head =.. L0, append(L0, [R], L), Goal =.. L,",
    "    flat(Expression, E, true, Body).",
    "flat(X, X, B, B) :- var(X), !.",
    "flat(X, X, B, B) :- number(X), !.",
    "flat(X, R, B0, B) :-",
    "    X =.. [F|As0], flats(As0, As, B0, B1), Y =.. [F|As],",
    "    (   functor(Y, F, N), memberchk(F/N, [(+)/2, (-)/2, (*)/2, sqrt/1]) -> R = Y, B = B1",
    "    ;   append([F|As], [R], G), Goal =.. G, B = ( B1, Goal )",
    "    ).",
    "flats([], [], B, B).",
    "flats([X|Xs], [Y|Ys], B0, B) :- flat(X, Y, B0, B1), flats(Xs, Ys, B1, B)."]).
source(areas, [
    ":- module(areas, []).",
    ":- use_module(functions).",
    "square(X) := X * X.",
    "circle(R) := 3 * square(R).",
    "ring(R, S) := circle(R) - circle(S).",
    "side(A, B) := sqrt(square(A) + square(B)).",
    "plain(X, Y) :- ring(X, 1, Y0), Y is Y0 + 1."]).
law(( loaded(functions), loaded(areas), areas:ring(3, 2, A), areas:side(3, 4, B),
     areas:plain(2, C) ), [A, B, C], [[15, 5.0, 10]]).
law(( clause(areas:circle(R, V), Body) ), R-V-Body, [A-B-(true, square(A, C), B is 3*C)]).

% Numbers are given out by one module to another and taken back, however the goal ends.
source(tickets, [
    ":- module(tickets, [with_ticket/2, free/1]).",
    ":- meta_predicate with_ticket(-, 0).",
    ":- dynamic free/1.",
    "free(1). free(2). free(3).",
    "with_ticket(T, G) :-",
    "    setup_call_cleanup(( retract(free(T)) -> true ; throw(none_left) ), G, asserta(free(T)))."]).
source(visitors, [
    ":- module(visitors, [visit/2]).",
    ":- use_module(tickets).",
    "visit([], []).",
    "visit([X|Xs], [X-T|Ts]) :- with_ticket(T, ( X \\== nobody, visit(Xs, Ts) ))."]).
law(( loaded(tickets), loaded(visitors), member(L, [[a], [a, b, c], [a, b, nobody], [a, b, c, d]]),
     catch(( visitors:visit(L, V) -> true ; V = failed ), Ball, V = Ball),
     findall(T, tickets:free(T), Free) ), V-Free,
    [[a-1]-[1, 2, 3], [a-1, b-2, c-3]-[1, 2, 3], failed-[1, 2, 3], none_left-[1, 2, 3]]).

% A module is replaced while the program goes on: what was imported is the new definition.
rewritten(Name, Lines) :- written(Name, Lines), loaded(Name).
source(tax, [
    ":- module(tax, [rate/1, on/2]).",
    "rate(10).",
    "on(X, Y) :- rate(R), Y is X * R // 100."]).
source(till, [
    ":- module(till, [paid/2]).",
    ":- use_module(tax).",
    "paid(X, Y) :- on(X, T), Y is X + T."]).
other(1, [
    ":- module(tax, [on/2]).",
    "rate(20).",
    "rate(1).",
    "on(X, Y) :- findall(R, rate(R), L), sum_list(L, S), Y is X * S // 100."]).
other(2, [
    ":- module(tax, [on/2]).",
    "on(_, 0)."]).
law(( loaded(tax), loaded(till), till:paid(200, A), other(1, L1), rewritten(tax, L1), till:paid(200, B),
     outcome(till:rate(_), O), other(2, L2), rewritten(tax, L2), till:paid(200, C), findall(P,
     ( member(P, [on/2, rate/1]), P = N/K, functor(H, N, K), predicate_property(tax:H, defined) ),
     Ps) ), [A, B, O, C, Ps], [[220, 242, yes, 200, [on/2]]]).

:- initialization(( written, check_laws(module_programs), halt )).
