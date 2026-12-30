/* Theorems as facts: a search over the laws of a group.
 *
 * A group has a product, a unit and inverses, and three laws that speak about the left side only.
 * That x * i(x) = 1 holds, too, is a small classic, since the proof has to go through i(i(x)).
 * The search finds it. What is proved is a fact for the next question. The proofs come in English,
 * and for the kernels of HOL Light, Dedukti and Lean, which know nothing of this program.
 *
 *     ?- text(told, right_inverse, Text), write(Text).
 */
:- use_module(library(lists)).
:- use_module(library(assoc)).
:- use_module(library(heaps)).

law(associativity, [X,Y,Z], (X*Y)*Z = X*(Y*Z)).
law(unit,          [X],     1*X = X).
law(inverse,       [X],     i(X)*X = 1).

% The questions. Each can use the answers to those before it.
question(right_inverse,  [X],   X*i(X) = 1).
question(right_unit,     [X],   X*1 = X).
question(double_inverse, [X],   i(i(X)) = X).
question(unit_inverse,   [],    i(1) = 1).

% theorem(?Name, ?Values, ?Equation, -Steps): what is proved, for all values. The steps use only the laws.
:- dynamic theorem/4.
known(Name, Values, Equation) :- law(Name, Values, Equation) ; theorem(Name, Values, Equation, _).

/* ---- The search ---- */

% proof(+From, +To, -Steps): from both ends at once until a term is known on both sides. The next term to look
% at is a small one that is not far from its end. Each step is step(Law, Values, Way, Place, Result). A step
% away from the unit needs a value to invent. It is taken from the parts of the question.
proof(From, To, Steps) :-
    parts(From=To, Parts0), findall(P, ( member(X, Parts0), ( P = X ; P = i(X) ) ), Parts1), sort(Parts1, Parts),
    end(From, A), end(To, B), meet(A, B, Parts, Term, A1, B1), !,
    way(Term, A1, [], First), way(Term, B1, [], Back), back(Back, To, [], Second), append(First, Second, Steps).

% A side has the terms still to be looked at, by size and distance, and how each known term is reached.
end(Term, Open-Known) :- list_to_heap([0-Term], Open), list_to_assoc([Term-start], Known).
meet(Open0-Known0, Other, Parts, Meet, Side, Last) :-
    get_from_heap(Open0, Distance, Term, Open1),
    findall(New-Step, step(Term, Parts, New, Step), News),
    seen(News, Term, Distance, Other, Open1-Known0, Side1, Meet),
    (   nonvar(Meet) -> Side = Side1, Last = Other ; meet(Other, Side1, Parts, Meet, Last, Side)   ).
seen([], _, _, _, Side, Side, _).
seen([New-Step|News], Term, Distance, Other, Open0-Known0, Side, Meet) :-
    (   get_assoc(New, Known0, _) -> seen(News, Term, Distance, Other, Open0-Known0, Side, Meet)
    ;   put_assoc(New, Known0, by(Term, Step), Known1),
        (   Other = _-Theirs, get_assoc(New, Theirs, _) -> Meet = New, Side = Open0-Known1
        ;   size(New, Size), size(Term, Size0), Distance1 is Distance+Size-Size0+1,
            add_to_heap(Open0, Distance1, New, Open1), seen(News, Term, Distance, Other, Open1-Known1, Side, Meet)
        )
    ).
way(Term, Side, Steps0, Steps) :-
    Side = _-Known, get_assoc(Term, Known, How),
    (   How = by(Before, Step) -> way(Before, Side, [Step|Steps0], Steps) ; Steps = Steps0   ).

% One law at one place, read from left to right or back.
step(Term, Parts, New, step(Law, Values, Way, Place, New)) :-
    place(Term, Part, New, Put, Place),
    known(Law, Values, Left = Right),
    (   Way = right, Part = Left, Put = Right ; Way = left, Part = Right, Put = Left   ),
    invented(Values, Parts).
invented([], _).
invented([V|Vs], Parts) :- ( var(V) -> member(V, Parts) ; true ), invented(Vs, Parts).

% place(+Term, -Part, -New, -Put, -Place): NEW is TERM with PUT for PART.
place(Term, Term, Put, Put, here).
place(A*B, Part, New*B, Put, left(Place)) :- place(A, Part, New, Put, Place).
place(A*B, Part, A*New, Put, right(Place)) :- place(B, Part, New, Put, Place).
place(i(A), Part, i(New), Put, inside(Place)) :- place(A, Part, New, Put, Place).

parts(From=To, Parts) :- findall(P, ( member(T, [From,To]), place(T, P, _, _, _), P \== 1 ), Ps), sort(Ps, Parts).
size(A*B, N) :- !, size(A, K), size(B, L), N is K+L+1.
size(i(A), N) :- !, size(A, K), N is K+1.
size(_, 1).

/* ---- What is proved becomes a fact ---- */

% answered(+Name, -Goal, -Steps): the shortest proof that uses the theorems before.
:- table answered/3.
answered(Name, From = To, Steps) :-
    findall(Q, question(Q, _, _), Names), append(Before, [Name|_], Names), !,
    forall(member(Q, Before), answered(Q, _, _)),
    question(Name, Vars, From = To), append(Vars, _, [x,y,z]),
    proof(From, To, Steps), unfolded(Steps, From, Laws),
    question(Name, Values, General), generalized(Vars, Values, Laws, Inner),
    assertz(theorem(Name, Values, General, Inner)).

% unfolded(+Steps, +From, -Laws): a theorem is replaced by its own steps, at the place where it is used.
unfolded([], _, []).
unfolded([step(Name, Values, Way, Place, New)|Steps], Old, Laws) :-
    (   law(Name, _, _) -> Laws = [step(Name, Values, Way, Place, New)|Rest]
    ;   theorem(Name, Values, Left = _, Inner0),
        (   Way = right -> Inner = Inner0 ; back(Inner0, Left, [], Inner)   ),
        moved(Inner, Place, Old, Laws, Rest)
    ),
    unfolded(Steps, New, Rest).
% The same proof from its end to its beginning.
back([], _, Steps, Steps).
back([step(Name, Values, Way, Place, New)|Steps], Old, Done, All) :-
    (   Way = right -> Other = left ; Other = right   ),
    back(Steps, New, [step(Name, Values, Other, Place, Old)|Done], All).
% The proof about a part of WHOLE, at PLACE.
moved([], _, _, Rest, Rest).
moved([step(Name, Values, Way, Inner, Part)|Steps], Place, Whole, [step(Name, Values, Way, There, New)|More], Rest) :-
    deeper(Place, Inner, There), place(Whole, _, New, Part, Place), !, moved(Steps, Place, New, More, Rest).
deeper(here, Place, Place).
deeper(left(A), Place, left(B)) :- deeper(A, Place, B).
deeper(right(A), Place, right(B)) :- deeper(A, Place, B).
deeper(inside(A), Place, inside(B)) :- deeper(A, Place, B).
% The names stand for any values.
generalized(Names, Values, Term, General) :-
    (   nth0(I, Names, Name), Name == Term -> nth0(I, Values, General)
    ;   compound(Term) -> Term =.. [F|As], maplist(generalized(Names, Values), As, Bs), General =.. [F|Bs]
    ;   General = Term
    ).

/* ---- For the kernel of HOL Light ---- */

% checked(+Goal, +Steps): the facts row(Id, Request, Premises) are the primitive steps of a proof,
% each after its premises. The operations are variables and a law is an assumption, an equation
% between two functions. So the theorem is about any type and any operations with these laws.
:- dynamic row/3.
checked(From = _, Steps) :-
    retractall(row(_, _, _)), hol(From, F), step('REFL'(F), none, First),
    foldl(chained, Steps, From-First, _).
chained(step(Name, Values, Way, Place, New), Old-Before, New-After) :-
    general(Name, Vars, Left, Right, Law),
    foldl(instance, Vars, Values, Law-(Left=Right), Equation-(L=R)),
    (   Way = right -> Turned = Equation ; turned(Equation, L, Turned)   ),
    placed(Place, Old, Turned, Whole), _ = R,
    step('TRANS', two(Before, Whole), After).

% A law with the variables a, b, c.
general(Name, Vars, Left, Right, Law) :-
    law(Name, Vs, Left = Right), append(Vs, _, [a, b, c]), Vars = Vs, !,
    hol(Left, L), hol(Right, R), maplist(hol, Vars, Hs),
    foldr(Hs, L, FL), foldr(Hs, R, FR),
    length(Hs, N), fun(N, Type), equation(Type, FL, FR, Assumption),
    step('ASSUME'(Assumption), none, Assumed),
    foldl(applied, Hs, Assumed, Applied),
    reduced(Hs, FL, LeftReduced), reduced(Hs, FR, RightReduced),
    foldl([H,F0,'A'(F0,H)]>>true, Hs, FL, Whole), turned(LeftReduced, Whole, Back),
    step('TRANS', two(Back, Applied), Half), step('TRANS', two(Half, RightReduced), Law).
foldr([], T, T).
foldr([H|Hs], T, 'L'(H, F)) :- foldr(Hs, T, F).
applied(H, F, G) :- step('REFL'(H), none, R), step('MK_COMB', two(F, R), G).
reduced([H|Hs], F, Id) :- F = 'L'(H, Body), step('BETA'('A'(F, H)), none, Id0), reduced(Hs, Body, Id0, Id).
reduced([], _, Id, Id).
reduced([H|Hs], F, Id0, Id) :-
    applied(H, Id0, Id1), F = 'L'(H, Body), step('BETA'('A'(F, H)), none, Id2),
    step('TRANS', two(Id1, Id2), Id3), reduced(Hs, Body, Id3, Id).
instance(Var, Value, Id0-(L0=R0), Id-(L=R)) :-
    hol(Var, V), hol(Value, H), step(inst(H, V), one(Id0), Id),
    put(L0, Var, Value, L), put(R0, Var, Value, R).
put(T, V, W, U) :- ( T == V -> U = W ; T = A*B -> put(A, V, W, A1), put(B, V, W, B1), U = A1*B1 ; T = i(A) -> put(A, V, W, A1), U = i(A1) ; U = T ).

% From A = B to B = A.
turned(Id, A0, Turned) :-
    (   A0 = 'A'(_, _) -> A = A0 ; hol(A0, A)   ), equals(EQ),
    step('REFL'(EQ), none, R0), step('MK_COMB', two(R0, Id), R1), step('REFL'(A), none, R2),
    step('MK_COMB', two(R1, R2), R3), step('EQ_MP', two(R3, R2), Turned).
placed(here, _, Id, Id).
placed(left(Place), A*B, Id0, Id) :-
    placed(Place, A, Id0, Id1), mul(M), hol(B, H), step('REFL'(M), none, R), step('MK_COMB', two(R, Id1), Id2),
    step('REFL'(H), none, S), step('MK_COMB', two(Id2, S), Id).
placed(right(Place), A*B, Id0, Id) :-
    placed(Place, B, Id0, Id1), mul(M), hol(A, H), step('REFL'('A'(M, H)), none, R), step('MK_COMB', two(R, Id1), Id).
placed(inside(Place), i(A), Id0, Id) :-
    placed(Place, A, Id0, Id1), inv(I), step('REFL'(I), none, R), step('MK_COMB', two(R, Id1), Id).

% The same step is written once.
step(Request, Premises, Id) :-
    (   row(Id0, Request0, Premises), Request0 == Request -> Id = Id0
    ;   aggregate_all(count, row(_, _, _), Id), assertz(row(Id, Request, Premises))
    ).

element('V'("G")).
fun(0, G) :- element(G).
fun(N, 'T'("fun", G, F)) :- N > 0, M is N-1, element(G), fun(M, F).
mul(v("mul", F)) :- fun(2, F).
inv(v("inv", F)) :- fun(1, F).
equals(E) :- element(G), equals(G, E).
equals(T, c("=", 'T'("fun", T, 'T'("fun", T, 'T'("bool"))))).
equation(T, L, R, 'A'('A'(E, L), R)) :- equals(T, E).
hol(A*B, 'A'('A'(M, HA), HB)) :- !, mul(M), hol(A, HA), hol(B, HB).
hol(i(A), 'A'(I, H)) :- !, inv(I), hol(A, H).
hol(1, v("one", G)) :- !, element(G).
hol(Name, v(Text, G)) :- element(G), atom_string(Name, Text).

/* ---- For Dedukti ---- */

% dedukti(+Goal, +Steps): writes a module with the theory and the proof as a term.
dedukti(From = To, Steps) :-
    format("(; Written by group_theory.pl. ;)~n~nG : Type.~nmul : G -> G -> G.~ninv : G -> G.~none : G.~n~n", []),
    format("eq : G -> G -> Type.~nrefl : a : G -> eq a a.~nsym : a : G -> b : G -> eq a b -> eq b a.~n", []),
    format("trans : a : G -> b : G -> c : G -> eq a b -> eq b c -> eq a c.~n", []),
    format("left : a : G -> b : G -> c : G -> eq a b -> eq (mul a c) (mul b c).~n", []),
    format("right : a : G -> b : G -> c : G -> eq a b -> eq (mul c a) (mul c b).~n", []),
    format("inside : a : G -> b : G -> eq a b -> eq (inv a) (inv b).~n~n", []),
    forall(( law(Name, Vars, L = R), append(Vars, _, [a,b,c]) ),
           ( maplist([V,A]>>format(atom(A), "~w : G -> ", [V]), Vars, As), atomic_list_concat(As, Bound),
             format("~w : ~weq ~@ ~@.~n", [Name, Bound, dk(L), dk(R)]) )),
    maplist([V,A]>>format(atom(A), "~w : G -> ", [V]), [x], [Free]),
    foldl(dk_step, Steps, From-dk_term("refl", [From]), _-Proof),
    format("~nthm theorem : ~weq ~@ ~@ :=~n  x => ", [Free, dk(From), dk(To)]), dk_proof(Proof), format(".~n", []).

dk_step(step(Name, Values, Way, Place, New), Old-Before, New-Proof) :-
    law(Name, Values, L = R), Used = dk_term(Name, Values),
    (   Way = right -> Step = Used, A = L, B = R ; Step = dk_term(sym, [L, R, Used]), A = R, B = L   ),
    dk_place(Place, Old, A, B, Step, _, Whole),
    (   Before = dk_term("refl", _) -> Proof = Whole
    ;   Before = dk_term(trans, [First|_]) -> Proof = dk_term(trans, [First, Old, New, Before, Whole])
    ;   dk_start(Before, First) -> Proof = dk_term(trans, [First, Old, New, Before, Whole])
    ).
% Where the first step starts.
dk_start(dk_term(sym, [_, Start, _]), Start).
dk_start(dk_term(Name, Values), Start) :- law(Name, Values, Start = _).
dk_start(dk_term(left, [A, _, C, _]), A*C).
dk_start(dk_term(right, [A, _, C, _]), C*A).
dk_start(dk_term(inside, [A, _, _]), i(A)).

dk_place(here, _, _, B, Step, B, Step).
dk_place(left(Place), A*C, L, R, Step0, B*C, dk_term(left, [A, B, C, Step])) :- dk_place(Place, A, L, R, Step0, B, Step).
dk_place(right(Place), C*A, L, R, Step0, C*B, dk_term(right, [A, B, C, Step])) :- dk_place(Place, A, L, R, Step0, B, Step).
dk_place(inside(Place), i(A), L, R, Step0, i(B), dk_term(inside, [A, B, Step])) :- dk_place(Place, A, L, R, Step0, B, Step).

dk_proof(dk_term(Name, Args)) :- format("(~w", [Name]), forall(member(A, Args), ( put_char(' '), dk_argument(A) )), put_char(')').
dk_argument(A) :- ( A = dk_term(_, _) -> dk_proof(A) ; dk(A) ).
dk(A*B) :- !, format("(mul ~@ ~@)", [dk(A), dk(B)]).
dk(i(A)) :- !, format("(inv ~@)", [dk(A)]).
dk(1) :- !, write(one).
dk(A) :- write(A).

/* ---- For Lean ---- */

% lean(+Goal, +Steps): writes the theorem and its proof as a stream of lean4export. Two things are equal if
% whatever holds of the first holds of the second. So a law is a hypothesis about all predicates, nothing
% has to be declared before, and each step hands a proof on.
lean(From = To, Steps) :-
    hypotheses(Laws), once(phrase(parts_named(From), [X|_])),
    binders([g-type, mul-arrow(g,arrow(g,g)), one-g, inv-arrow(g,g)|Laws], Outer),
    append(Outer, [X-g, p-arrow(g,prop)], Around),
    about(From, F), about(To, T),
    foldl(lean_step, Steps, From-h, _-Proof),
    around(Around, pi, arrow(app(p,F), app(p,T)), Type),
    around(Around, lam, lam(h, app(p,F), Proof), Value),
    export(Type, Value).
parts_named(A*B) --> !, parts_named(A), parts_named(B).
parts_named(i(A)) --> !, parts_named(A).
parts_named(1) --> !, [].
parts_named(X) --> [X].
binders(Bs, Bs).
around([], _, Body, Body).
around([Name-Type|Bs], Kind, Body0, Term) :- around(Bs, Kind, Body0, Body), Term =.. [Kind, Name, Type, Body].

% The laws as hypotheses: for all values and all p, p(Left) -> p(Right).
hypotheses(Laws) :-
    findall(Name-Type,
            ( law(Name, Vars, Left = Right), append(Vars, _, [a,b,c]), about(Left, L), about(Right, R),
              findall(V-g, member(V, Vars), Bs), append(Bs, [q-arrow(g,prop)], All),
              around(All, pi, arrow(app(q,L), app(q,R)), Type) ),
            Laws).

% H proves p(Old). The law, applied to the predicate of what stands at the place, proves p(New). A law
% that is read from right to left is applied to the predicate `from there one gets to p(New)'.
lean_step(step(Name, Values, Way, Place, New), Old-H, New-Proof) :-
    law(Name, Values, Left = Right), foldl([V,F0,app(F0,W)]>>about(V, W), Values, Name, Law),
    place(Old, _, Hole, z, Place), !, about(Hole, Z), about(New, N), about(Left, L), about(Right, R),
    (   Way = right -> Proof = app(app(Law, lam(z, g, app(p,Z))), H), _ = L-R
    ;   Proof = app(app(app(Law, lam(z, g, arrow(app(p,Z), app(p,N)))), lam(k, app(p,N), k)), H)
    ).
about(A*B, app(app(mul, X), Y)) :- !, about(A, X), about(B, Y).
about(i(A), app(inv, X)) :- !, about(A, X).
about(1, one) :- !.
about(X, X).

% The stream numbers names, levels and expressions. The same expression is written once.
export(Type, Value) :-
    retractall(row(_, _, _)),
    format("{\"meta\":{\"exporter\":{\"name\":\"group_theory.pl\",\"version\":\"1\"},\"format\":{\"version\":\"3.2.0\"},\c
\"lean\":{\"githash\":\"\",\"version\":\"4.38.0\"}}}~n", []),
    format("{\"il\":1,\"succ\":0}~n", []),
    name_id(theorem, N), expr(Type, [], T), expr(Value, [], V),
    format("{\"thm\":{\"all\":[~w],\"levelParams\":[],\"name\":~w,\"type\":~w,\"value\":~w}}~n", [N,N,T,V]).
name_id(Name, Id) :-
    (   row(name, Name, Id0) -> Id = Id0
    ;   aggregate_all(count, row(name, _, _), K), Id is K+1, assertz(row(name, Name, Id)),
        format("{\"in\":~w,\"str\":{\"pre\":0,\"str\":\"~w\"}}~n", [Id, Name])
    ).
line_id(Text, Id) :-
    (   row(expr, Text, Id0) -> Id = Id0
    ;   aggregate_all(count, row(expr, _, _), Id), assertz(row(expr, Text, Id)), format("{\"ie\":~w,~w}~n", [Id, Text])
    ).
expr(type, _, Id) :- !, line_id('"sort":1', Id).
expr(prop, _, Id) :- !, line_id('"sort":0', Id).
expr(app(F, A), Vars, Id) :- !,
    expr(F, Vars, I), expr(A, Vars, J), format(atom(Text), "\"app\":{\"arg\":~w,\"fn\":~w}", [J, I]), line_id(Text, Id).
expr(arrow(A, B), Vars, Id) :- !, bound('forallE', '_', A, B, Vars, Id).
expr(pi(Name, A, B), Vars, Id) :- !, bound('forallE', Name, A, B, Vars, Id).
expr(lam(Name, A, B), Vars, Id) :- !, bound(lam, Name, A, B, Vars, Id).
expr(Name, Vars, Id) :- nth0(N, Vars, Name), !, format(atom(Text), "\"bvar\":~w", [N]), line_id(Text, Id).
bound(Kind, Name, A, B, Vars, Id) :-
    name_id(Name, N), expr(A, Vars, I), expr(B, [Name|Vars], J),
    format(atom(Text), "\"~w\":{\"binderInfo\":\"default\",\"body\":~w,\"name\":~w,\"type\":~w}", [Kind, J, N, I]),
    line_id(Text, Id).

/* ---- In English ---- */

% told(+Goal, +Steps): a grammar for proofs.
told(Goal, Steps) :- phrase(story(Goal, Steps), Words), atomic_list_concat(Words, Text), format("~w~n", [Text]).
story(From = To, Steps) -->
    ["Theorem. In every group ", T, ".\n", "Proof. We start with ", F, "."],
    { shown(From = To, T), shown(From, F) }, told_steps(Steps, From, first), [" That was to be shown.\n"].
told_steps([], _, _) --> [].
told_steps([step(Name, Values, Way, _, New)|Steps], _, When) -->
    lead(When, Steps), because(Name, Values, Way), [" this is ", N, "."], { shown(New, N) },
    told_steps(Steps, New, later).
lead(_, []) --> !, ["\n  Finally, "].
lead(first, _) --> ["\n  First, "].
lead(later, _) --> ["\n  Then, "].
because(unit, [X], left) --> ["since 1 is a left unit of ", T, ","], { shown(X, T) }.
because(unit, [X], right) --> ["leaving out the unit before ", T, ","], { shown(X, T) }.
because(inverse, [X], left) --> ["writing 1 as ", T, ","], { shown(i(X)*X, T) }.
because(inverse, [X], right) --> ["since ", I, " is a left inverse of ", T, ","], { shown(i(X), I), shown(X, T) }.
because(associativity, _, _) --> ["by associativity,"], !.
because(Name, Values, _) --> { theorem(Name, Values, Equation, _), shown(Equation, T) }, ["as we know that ", T, ","].

shown(L = R, T) :- !, shown(L, A), shown(R, B), format(atom(T), "~w = ~w", [A, B]).
shown(Term, T) :- phrase(expression(Term), Parts), atomic_list_concat(Parts, T).
expression(A*B) --> !, factor(A), ["·"], factor(B).
expression(i(A)) --> !, base(A), ["⁻¹"].
expression(A) --> [A].
factor(A*B) --> !, ["("], expression(A*B), [")"].
factor(A) --> expression(A).
base(A) --> { compound(A) }, !, ["("], expression(A), [")"].
base(A) --> [A].

/* ---- For the MeTTa program ---- */

% steps(+Name) leaves the primitive steps for HOL Light in row/3. text(+Kind, +Name, -Text) is a text in the
% language KIND, which is told, dedukti or lean.
steps(Name) :- laws_only(Name, Goal, Steps), checked(Goal, Steps).
text(Kind, Name, Text) :-
    (   Kind == told -> answered(Name, Goal, Steps) ; laws_only(Name, Goal, Steps)   ),
    with_output_to(string(Text0), call(Kind, Goal, Steps)), split_string(Text0, "", "\n", [Text]).
laws_only(Name, Goal, Steps) :-
    answered(Name, _, _), theorem(Name, Vars, Goal, Steps), append(Vars, _, [x,y,z]).
