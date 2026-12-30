:- module(system_expansion, [
    expand_term/2, expand_term/4, expand_goal/2, expand_goal/4, dcg_translate_rule/2,
    dcg_translate_rule/4, call_dcg/3, compile_aux_clauses/1, var_property/2, prolog_load_context/2,
    '$expand_sentence'/8, '$condition'/3
]).
:- autoload(library(error)).
:- autoload(library(sha)).
:- autoload(library(lists)).
:- meta_predicate call_dcg(//, ?, ?).

/* What a text says is rewritten before it is compiled. A sentence passes the
 * hooks term_expansion/2,4 of the module that is being loaded, of user and
 * of system. Grammar rules become clauses. Then the goals of every body pass
 * goal_expansion/2,4 of the same modules until nothing changes, and a term
 * that takes a value from a dict becomes a call of ./3 before the goal.
 *
 * Hooks are h(Module, Arity) terms. Those for sentences come in one list for
 * each module. A place, if it is known, is a term as read_term/2 gives it
 * for the option subterm_positions. */
expand_term(Term, Expanded) :- expand_term(Term, _, Expanded, _).
expand_term(Term, Place, Expanded, NewPlace) :-
    (   nonvar(Term), acyclic_term(Term)
    ->  '$expansion_hooks'(Module, Hooks, Goals),
        (   nb_current('$term', Outer) -> true ; Outer = []   ),
        b_setval('$term', Term),
        sentences(Term, Place, Terms, NewPlace, Hooks, in(Module, Goals, true)),
        b_setval('$term', Outer)
    ;   Terms = Term, NewPlace = Place
    ),
    Expanded = Terms.

/* A sentence of a text that is being loaded. Takes tells whether it takes
 * values from dicts. */
'$expand_sentence'(Load, Module, Hooks, Goals, Takes, Term, Place, Names) :-
    b_setval('$term', Term),
    b_setval('$variable_names', Names),
    rewritten(Hooks, Term, Place, Term1, Place1),
    (   Goals == [], Takes == false, Term1 == Term, stands(Term) -> List = [Term]
    ;   sentence(Term, Term1, Place1, Terms, _, in(Module, Goals, Takes)),
        (   nonvar(Terms), ( Terms = [_|_] ; Terms = [] ) -> List = Terms
        ;   List = [Terms]
        )
    ),
    '$load_terms'(Load, List, Names).

/* A clause that no hook has rewritten stands as it is, where its module has
 * no hooks for goals and no goal of it names another module. */
stands(Term) :- var(Term), !, fail.
stands((_:-Body)) :- !, plain(Body).
stands((:-Goal)) :- !, plain(Goal).
stands((_-->_)) :- !, fail.
stands((_==>_)) :- !, fail.
stands((_=>_)) :- !, fail.
stands((?-_)) :- !, fail.
stands([]) :- !, fail.
stands([_|_]) :- !, fail.
stands(_).
plain(Goal) :- var(Goal), !.
plain((A,B)) :- !, plain(A), plain(B).
plain((A;B)) :- !, plain(A), plain(B).
plain((A->B)) :- !, plain(A), plain(B).
plain((A*->B)) :- !, plain(A), plain(B).
plain(\+A) :- !, plain(A).
plain(_:_) :- !, fail.
plain(_).

sentences(Term, Place, Terms, NewPlace, Hooks, In) :-
    rewritten(Hooks, Term, Place, Term1, Place1),
    sentence(Term, Term1, Place1, Terms, NewPlace, In).
sentence(Term, Term1, Place, Terms, NewPlace, In) :-
    (   Term1 == Term -> In1 = In
    ;   In = in(Module, Goals, _), In1 = in(Module, Goals, true)
    ),
    clauses(Term1, Place, Terms, NewPlace, In1).

/* What a module makes of a sentence is what the next one sees. If it is a
 * list, the next one sees its elements. */
rewritten([], Term, Place, Term, Place).
rewritten([Hooks|More], Term0, Place0, Term, Place) :-
    (   var(Term0)
    ->  Term = Term0, Place = Place0
    ;   sentence_hook(Hooks, Term0, Place0, Term1, Place1)
    ->  (   nonvar(Term1), Term1 = [_|_]
        ->  complete(Term1),
            elements(Term1, Place1, More, Term, [])
        ;   rewritten(More, Term1, Place1, Term, Place)
        )
    ;   rewritten(More, Term0, Place0, Term, Place)
    ).

sentence_hook([h(Module, 4)|_], Term0, Place0, Term, Place) :-
    asked(Module:term_expansion(Term0, Place0, Term, Place)), !.
sentence_hook([h(Module, 2)|_], Term0, Place, Term, Place) :-
    asked(Module:term_expansion(Term0, Term)), !.
sentence_hook([_|Hooks], Term0, Place0, Term, Place) :-
    sentence_hook(Hooks, Term0, Place0, Term, Place).

elements([], _, _, Terms, Terms).
elements([Term0|List], Place, Hooks, Terms, Rest) :-
    (   nonvar(Term0), Term0 = [_|_]
    ->  complete(Term0),
        elements(Term0, Place, Hooks, Terms, Terms1)
    ;   rewritten(Hooks, Term0, Place, Term, _),
        (   nonvar(Term), Term = [_|_]
        ->  elements(Term, Place, [], Terms, Terms1)
        ;   Terms = [Term|Terms1]
        )
    ),
    elements(List, Place, Hooks, Terms1, Rest).

complete(List) :- ( is_list(List) -> true ; type_error(list, List) ).

/* The clauses and directives that sentences stand for. */
clauses(Term, Place, Term, Place, _) :- var(Term), !.
clauses([], Place, [], Place, _) :- !.
clauses([Term|Terms], Place0, Clauses, Place, In) :- !,
    complete([Term|Terms]),
    places(Place0, Places0, Place, Places),
    each([Term|Terms], Places0, Clauses, Places, In).
clauses(Grammar, Place0, Clauses, Place, In) :- grammar(Grammar), !,
    dcg_translate_rule(Grammar, Place0, Rule, Place1),
    clause(Rule, Place1, Clause, Place, In),
    nonterminal(Rule, In, Clause, Clauses).
clauses(Term, Place0, Clause, Place, In) :- clause(Term, Place0, Clause, Place, In).

/* Each clause has the place of the term in the list that it stands for. */
places(Place, _, _, unknown) :- var(Place), !.
places(list_position(From, To, Places0, Tail), Places0, list_position(From, To, Places, Tail), Places) :- !.
places(Place, all(Place), Places, Places).
each([], _, [], Places, _) :- ( Places == unknown -> true ; Places = [] ).
each([Term|Terms], Places0, Clauses, Places, In) :-
    (   nonvar(Places0), ( Places0 = [Place0|Next] ; Places0 = all(Place0), Next = Places0 ) -> true ; true   ),
    clauses(Term, Place0, Some, Place1, In),
    (   nonvar(Some), Some = [_|_]
    ->  joined(Some, Rest, Clauses),
        (   nonvar(Term), Term = [_|_] -> Place = Place0 ; Place = Place1   )
    ;   Clauses = [Some|Rest], Place = Place1
    ),
    (   Places == unknown -> More = unknown
    ;   nonvar(Some), Some = [_|_] -> same_place(Some, Place, More, Places)
    ;   Places = [Place|More]
    ),
    each(Terms, Next, Rest, More, In).
joined([], List, List).
joined([X|Xs], List, [X|Ys]) :- joined(Xs, List, Ys).
same_place([], _, List, List).
same_place([_|Xs], Place, List, [Place|Places]) :- same_place(Xs, Place, List, Places).

grammar((_-->_)).
grammar((_==>_)).

/* The first rule of a nonterminal declares it, unless the text is only
 * looked at. */
nonterminal(Rule, in(Module, _, _), Clause, Clauses) :-
    (   Rule = (Head:-_) -> true ; Rule = (Head,_=>_) -> true ; Rule = (Head=>_)   ),
    owner(Head, Module, Owner, Plain),
    functor(Plain, Name, Arity),
    (   ( current_prolog_flag(xref, true) ; '$nonterminal'(Owner, Name, Arity)
        ; Owner \== Module, current_prolog_flag(sandboxed_load, true) )
    ->  Clauses = Clause
    ;   (   Head = _:_ -> Indicator = Module:Owner:Name/Arity
        ;   Indicator = Module:Name/Arity
        ),
        Clauses = [(:- non_terminal(Indicator)), Clause]
    ).
owner(Term, Module, Owner, Plain) :-
    (   Term = Inner:Rest, atom(Inner) -> owner(Rest, Inner, Owner, Plain)
    ;   Owner = Module, Plain = Term
    ).

dcg_translate_rule(Rule, Clause) :- dcg_translate_rule(Rule, _, Clause, _).
dcg_translate_rule(Rule, Place, Clause, NewPlace) :-
    (   nonvar(Rule), grammar(Rule)
    ->  '$dcg_clause'(Rule, Translated),
        % A hook may have made the rule from something else, whose place says nothing of it.
        ( rule_place(Rule, Place, NewPlace) -> true ; true ),
        Clause = Translated
    ;   throw(error(existence_error(matching_rule,
                                    dcg_translate_rule(Rule, Place, Clause, NewPlace)), _))
    ).

/* As phrase/3, between any two terms. */
call_dcg(Body, In, Out) :-
    strip_module(Body, _, Plain),
    (   ( callable(Plain) ; string(Plain) ; Plain == [] ) -> true
    ;   ( var(Plain) -> Formal = instantiation_error ; Formal = type_error(callable, Plain) ),
        throw(error(Formal, context('$dcg':call_dcg/3, _)))
    ),
    catch('$expand_phrase'(phrase(Body, In0, Out0), Goal), error(Formal, _),
          ( ( Formal = type_error(list, _) -> true ; Context = context('$dcg':call_dcg/3, _) ),
            throw(error(Formal, Context)) )),
    In0 = In, Out0 = Out,
    call(Goal).

clause((Head0:-Body0), Place0, Clause, Place, In) :- !,
    within(Place0, [PlaceH,PlaceB0], [PlaceH,PlaceB], Place),
    (   method(Head0, Head, Value0)
    ->  taken(Value0, Value, Calls, []),
        last_argument(Head, Value),
        goal(Body0, PlaceB0, Body, PlaceB, In, [], [Head0], _),
        conjunction(Calls, Last),
        Clause = (Head:-Body,Last)
    ;   head(Head0, Head, Calls, In),
        goal(Body0, PlaceB0, Body1, PlaceB, In, [], [Head0], _),
        before(Calls, Body1, Body),
        Clause = (Head:-Body)
    ).
clause((Head0=>Body0), Place0, (Head=>Body), Place, In) :- !,
    within(Place0, [PlaceH0,PlaceB0], [PlaceH,PlaceB], Place),
    (   nonvar(Head0), Head0 = (Only0,Guard0)
    ->  within(PlaceH0, [PlaceO,PlaceG0], [PlaceO,PlaceG], PlaceH),
        head(Only0, Only, Calls, In),
        goal(Guard0, PlaceG0, Guard, PlaceG, In, [], [Only0], New),
        Head = (Only,Guard),
        Seen = [New,Only0]
    ;   head(Head0, Head, Calls, In), PlaceH = PlaceH0, Seen = [Head0]
    ),
    goal(Body0, PlaceB0, Body1, PlaceB, In, [], Seen, _),
    before(Calls, Body1, Body).
clause((:- Goal0), Place0, (:- Goal), Place, In) :- !,
    within(Place0, [PlaceG0], [PlaceG], Place),
    goal(Goal0, PlaceG0, Goal, PlaceG, In, [], [], _).
clause((?- Goal0), Place, (?- Goal), Place, in(Module, _, Takes)) :- !,
    goal(Goal0, _, Goal, _, in(Module, [], Takes), [], [], _).
clause(Term, Place, Clause, Place, In) :-
    (   method(Term, Head, Value0)
    ->  taken(Value0, Value, Calls, []),
        last_argument(Head, Value),
        conjunction(Calls, Body),
        Clause = (Head:-Body)
    ;   head(Term, Head, Calls, In),
        (   Calls == [] -> Clause = Head ; conjunction(Calls, Body), Clause = (Head:-Body)   )
    ).

/* Dict.Function := Value defines Function for the dicts whose tag is the
 * module, as a predicate with the dict and the value as last arguments. */
method(Term, Head, Value) :- nonvar(Term), Term = (Call:=Value), method(Call, Head).
method(Call, Head) :-
    nonvar(Call),
    (   Call = Module:Inner
    ->  Head = Module:Plain, method(Inner, Plain)
    ;   takes(Call, Dict, Function),
        must_be(compound, Function),
        compound_name_arguments(Function, Name, Arguments0),
        joined(Arguments0, [Dict,_], Arguments),
        compound_name_arguments(Head, Name, Arguments)
    ).
last_argument(_:Head, Value) :- !, last_argument(Head, Value).
last_argument(Head, Value) :- functor(Head, _, Arity), arg(Arity, Head, Value).

/* goal(+Goal0, +Place0, -Goal, -Place, +In, +Done, +Seen, -New). In has the
 * module, its hooks and whether values are taken from dicts here. Done has
 * the goals that were rewritten into this one, which are not rewritten once
 * more. Seen has what stands before the goal, and New what the goal adds. */
goal(Goal, Place, Goal, Place, _, _, _, Goal) :- var(Goal), !.
goal(Module:Goal0, Place0, Module:Goal, Place, in(_, _, Takes), Done, Seen, New) :-
    atom(Module), !,
    '$goal_hooks'(Module, Hooks),
    within(Place0, [PlaceM,PlaceG0], [PlaceM,PlaceG], Place),
    In = in(Module, Hooks, Takes),
    of_module(Hooks, Module, goal(Goal0, PlaceG0, Goal, PlaceG, In, Done, Seen, New)).
goal(Goal0, Place0, Goal, Place, In, Done, Seen, New) :-
    In = in(_, Hooks, _), Hooks = [_|_],
    \+ same_member(Goal0, Done),
    b_setval('$seen', Seen),
    goal_hook(Hooks, Goal0, Place0, Goal1, Place1), !,
    goal(Goal1, Place1, Goal, Place, In, [Goal0|Done], Seen, New).
goal((A0,B0), Place0, (A,B), Place, In, Done, Seen, [NewB|NewA]) :- !,
    within(Place0, [PlaceA0,PlaceB0], [PlaceA,PlaceB], Place),
    goal(A0, PlaceA0, A, PlaceA, In, Done, Seen, NewA),
    goal(B0, PlaceB0, B, PlaceB, In, Done, [NewA|Seen], NewB).
goal((A0->B0), Place0, (A->B), Place, In, Done, Seen, [NewB|NewA]) :- !,
    within(Place0, [PlaceA0,PlaceB0], [PlaceA,PlaceB], Place),
    goal(A0, PlaceA0, A, PlaceA, In, Done, Seen, NewA),
    goal(B0, PlaceB0, B, PlaceB, In, Done, [NewA|Seen], NewB).
goal((A0*->B0), Place0, (A*->B), Place, In, Done, Seen, [NewB|NewA]) :- !,
    within(Place0, [PlaceA0,PlaceB0], [PlaceA,PlaceB], Place),
    goal(A0, PlaceA0, A, PlaceA, In, Done, Seen, NewA),
    goal(B0, PlaceB0, B, PlaceB, In, Done, [NewA|Seen], NewB).
goal((A0;B0), Place0, (A;B), Place, In, Done, Seen, [NewB|NewA]) :- !,
    within(Place0, [PlaceA0,PlaceB0], [PlaceA,PlaceB], Place),
    goal(A0, PlaceA0, Left, LeftPlace, In, Done, Seen, NewA),
    % A conditional introduced by a hook belongs to the left goal.
    % It cannot commit the disjunction that surrounds the source call.
    (   nonvar(Left), Left = (_->_), \+ (nonvar(A0), A0 = (_->_))
    ->  A = (Left,true)
    ;   A = Left, PlaceA = LeftPlace
    ),
    goal(B0, PlaceB0, B, PlaceB, In, Done, Seen, NewB).
goal(\+A0, Place0, \+A, Place, In, Done, Seen, []) :- !,
    within(Place0, [PlaceA0], [PlaceA], Place),
    goal(A0, PlaceA0, A, PlaceA, In, Done, Seen, _).
goal(Goal0, Place0, Goal, Place, In, Done, Seen, Goal1) :-
    In = in(Module, Hooks, Takes),
    (   ( Takes == true -> true ; Done = [_|_] ), functional(Goal0) -> Values = true
    ;   Values = false
    ),
    (   ( Values == true -> true ; Hooks = [_|_] ),
        compound(Goal0), arg(1, Goal0, _), functor(Goal0, Name, Arity),
        '$goal_arguments'(Module, Name, Arity, Kinds)
    ->  Goal0 =.. [_|Arguments0],
        length(Places0, Arity), length(Places, Arity),
        within(Place0, Places0, Places, Place),
        arguments(Arguments0, Kinds, Places0, Arguments, Places, In, Done, [Goal0|Seen]),
        Goal1 =.. [Name|Arguments]
    ;   Goal1 = Goal0, Place = Place0
    ),
    (   Values == true -> values(Goal1, Goal) ; Goal = Goal1   ).

/* A hook that asks for the module of the text gets the one that qualifies the goal. */
of_module([], _, Rewriting) :- !, call(Rewriting).
of_module(_, Module, Rewriting) :-
    '$current_source_module'(Before),
    (   Before == Module -> call(Rewriting)
    ;   setup_call_cleanup('$set_source_module'(Module), once(Rewriting), '$set_source_module'(Before))
    ).

goal_hook([h(Module, 4)|_], Goal0, Place0, Goal, Place) :-
    asked(Module:goal_expansion(Goal0, Place0, Goal, Place)), Goal \== Goal0, !.
goal_hook([h(Module, 2)|_], Goal0, Place, Goal, Place) :-
    asked(Module:goal_expansion(Goal0, Goal)), Goal \== Goal0, !.
goal_hook([_|Hooks], Goal0, Place0, Goal, Place) :-
    goal_hook(Hooks, Goal0, Place0, Goal, Place).
same_member(Term, [Other|Terms]) :- ( Term == Other -> true ; same_member(Term, Terms) ).

/* The arguments that are goals: 0, a goal; N, one that lacks N arguments;
 * ^, a goal after Variable^. */
arguments([], [], [], [], [], _, _, _).
arguments([X0|Xs0], [Kind|Kinds], [Place0|Places0], [X|Xs], [Place|Places], In, Done, Seen) :-
    (   nonvar(X0), argument(Kind, X0, Place0, X1, Place1, In, Done, Seen)
    ->  X = X1, Place = Place1
    ;   X = X0, Place = Place0
    ),
    arguments(Xs0, Kinds, Places0, Xs, Places, In, Done, Seen).

argument(0, Goal0, Place0, Goal, Place, In, Done, Seen) :- !,
    goal(Goal0, Place0, Goal, Place, In, Done, Seen, _).
argument(^, Goal0, Place0, Goal, Place, In, Done, Seen) :- !,
    quantified(Goal0, Place0, Goal, Place, In, Done, Seen).
argument(N, Goal0, _, Goal, _, in(Module, Hooks, _), Done, Seen) :-
    integer(N), callable(Goal0), \+ functional(Goal0),
    length(Extra, N),
    extended(Goal0, Extra, Full0),
    goal(Full0, _, Full, _, in(Module, Hooks, false), Done, Seen, _),
    Full \== Full0,
    (   shortened(Full, Extra, Goal) -> true
    ;   auxiliary(Goal0, Extra, Full, Module, Goal)
    ).

/* A variable that comes from the rewriting is no answer of the goal. In X^Module:Goal the text has
 * (X^Module):Goal, and the hooks are those of the module around it. */
quantified(Goal, Place, Goal, Place, _, _, _) :- var(Goal), !.
quantified(X^Goal0, Place0, X^Goal, Place, In, Done, Seen) :- !,
    within(Place0, [PlaceX,PlaceG0], [PlaceX,PlaceG], Place),
    quantified(Goal0, PlaceG0, Goal, PlaceG, In, Done, Seen).
quantified(Module:Goal0, Place0, Module:Goal, Place, In, Done, Seen) :- !,
    within(Place0, [PlaceM,PlaceG0], [PlaceM,PlaceG], Place),
    quantified(Goal0, PlaceG0, Goal, PlaceG, In, Done, Seen).
quantified(Goal0, Place0, Goal, Place, In, Done, Seen) :-
    goal(Goal0, Place0, Goal1, Place, In, Done, Seen, _),
    (   Goal1 == Goal0
    ->  Goal = Goal1
    ;   term_variables(Goal0, Old), term_variables(Goal1, All),
        others(All, Old, New),
        (   New == [] -> Goal = Goal1 ; Bound =.. [v|New], Goal = Bound^Goal1   )
    ).
others([], _, []).
others([V|Vs], Old, New) :-
    (   same_member(V, Old) -> New = Rest ; New = [V|Rest]   ),
    others(Vs, Old, Rest).

extended(Goal0, Extra, Full) :-
    (   Goal0 = Module:Goal
    ->  atom(Module), callable(Goal), Full = Module:Inner, extended(Goal, Extra, Inner)
    ;   Goal0 =.. List0, joined(List0, Extra, List), Full =.. List
    ).
shortened(Full, Extra, Goal) :-
    callable(Full),
    (   Full = Module:Inner
    ->  atom(Module), Goal = Module:Short, shortened(Inner, Extra, Short)
    ;   \+ control(Full),
        Full =.. List, joined(List0, Extra0, List), Extra0 == Extra, !,
        List0 = [_|_],
        term_variables(List0, Vars), others(Extra, Vars, Others), Others == Extra,
        Goal =.. List0
    ).
control((_,_)).
control((_;_)).
control((_->_)).
control((_*->_)).

/* A closure that is no longer one call becomes a predicate, with the
 * variables of the closure as its first arguments. The same definition has
 * the same name. */
auxiliary(Goal0, Extra, Body, Module, Goal) :-
    term_variables(Goal0, Free),
    joined(Free, Extra, Arguments),
    copy_term(Arguments-Body, Copy), numbervars(Copy, 0, _),
    format(atom(Text), '~k', [Copy]),
    sha_hash(Text, Hash, [encoding(utf8)]), hash_atom(Hash, Hex),
    atom_concat('__aux_wrapper_', Hex, Name),
    Goal =.. [Name|Free],
    Head =.. [Name|Arguments],
    functor(Head, _, Arity),
    (   '$load_defines'(Module, Name, Arity) -> true
    ;   compile_aux_clauses([(Module:Head:-Module:Body)])
    ).

/* Values that a goal takes from dicts are asked for before it. */
values(Goal0, Goal) :-
    (   functional(Goal0)
    ->  taken(Goal0, Goal1, Calls, []),
        (   var(Goal1) -> Goal2 = call(Goal1) ; Goal2 = Goal1   ),
        before(Calls, Goal2, Goal)
    ;   Goal = Goal0
    ).
functional(Term) :-
    compound(Term), arg(1, Term, _),
    functor(Term, Name, Arity),
    (   Name == '.', Arity =:= 2 -> true ; functional(1, Arity, Term)   ).
functional(I, Arity, Term) :-
    arg(I, Term, X),
    (   I =:= Arity -> functional(X)
    ;   functional(X) -> true
    ;   I1 is I+1, functional(I1, Arity, Term)
    ).
takes(Term, Dict, Function) :-
    compound(Term), arg(1, Term, Dict), functor(Term, '.', 2), arg(2, Term, Function).

taken(Term, Value, Calls, Rest) :-
    (   takes(Term, Dict0, Function0)
    ->  taken(Dict0, Dict, Calls, Calls1),
        taken(Function0, Function, Calls1, [Call|Rest]),
        functor(Call, '.', 3), arg(1, Call, Dict), arg(2, Call, Function), arg(3, Call, Value)
    ;   compound(Term), arg(1, Term, _)
    ->  Term =.. [Name|Arguments0],
        all_taken(Arguments0, Arguments, Calls, Rest),
        Value =.. [Name|Arguments]
    ;   Value = Term, Calls = Rest
    ).
all_taken([], [], Calls, Calls).
all_taken([X0|Xs0], [X|Xs], Calls, Rest) :-
    taken(X0, X, Calls, Calls1), all_taken(Xs0, Xs, Calls1, Rest).

head(Head0, Head, Calls, in(_, _, Takes)) :-
    (   Takes == true, functional(Head0) -> taken(Head0, Head, Calls, [])
    ;   Head = Head0, Calls = []
    ).
before([], Goal, Goal).
before([Call|Calls], Goal, (Call,Goals)) :- before(Calls, Goal, Goals).
conjunction([], true).
conjunction([Call|Calls], Goal) :-
    (   Calls == [] -> Goal = Call ; Goal = (Call,Goals), conjunction(Calls, Goals)   ).

/* Places in a translated grammar rule. A nonterminal gets its two arguments
 * at its end. A goal that the translation adds has no width. */
rule_place(_, Place, _) :- var(Place), !.
rule_place(Rule, parentheses_term_position(From, To, Place0), Place) :- !,
    Place = parentheses_term_position(From, To, Place1),
    rule_place(Rule, Place0, Place1).
rule_place((Left-->Right), term_position(From, To, NameFrom, NameTo, [Left0, Right0]), Place) :- !,
    Place = term_position(From, To, NameFrom, NameTo, [Head, Body]),
    (   nonvar(Left), Left = (Nonterminal, Pushback)
    ->  bare(Left0, term_position(_, _, _, _, [Head0, Pushback0])),
        body_place(Nonterminal, Head0, Head),
        body_place(Pushback, Pushback0, Back),
        body_place(Right, Right0, Right1),
        Body = term_position(0, 0, 0, 0, [Right1, Back])
    ;   body_place(Left, Left0, Head),
        body_place(Right, Right0, Body)
    ).
rule_place(_, term_position(From, To, NameFrom, NameTo, _), term_position(From, To, NameFrom, NameTo, [_, _])).

bare(parentheses_term_position(_, _, Place0), Place) :- !, bare(Place0, Place).
bare(Place, Place).

body_place(_, Place, _) :- var(Place), !.
body_place(Body, Place, Place) :- var(Body), !.
body_place(Body, parentheses_term_position(From, To, Place0), Place) :- !,
    Place = parentheses_term_position(From, To, Place1),
    body_place(Body, Place0, Place1).
body_place(Body, term_position(From, To, NameFrom, NameTo, [A0, B0]), Place) :-
    grammar_control(Body, A, B), !,
    Place = term_position(From, To, NameFrom, NameTo, [A1, B1]),
    body_place(A, A0, A1),
    body_place(B, B0, B1).
body_place(_:Body, term_position(From, To, NameFrom, NameTo, [Module, Place0]), Place) :- !,
    Place = term_position(From, To, NameFrom, NameTo, [Module, Place1]),
    body_place(Body, Place0, Place1).
body_place(\+Body, term_position(From, To, NameFrom, NameTo, [Place0]), Place) :- !,
    Place = term_position(From, To, From, To, [term_position(From, To, NameFrom, NameTo, [Place1]), Added]),
    added(To, Added),
    body_place(Body, Place0, Place1).
body_place({_}, brace_term_position(From, To, Goal), Place) :- !,
    Place = term_position(From, To, From, From, [Goal, Added]),
    added(To, Added).
body_place(!, From-To, Place) :- !,
    Place = term_position(From, To, From, To, [From-To, Added]),
    added(To, Added).
body_place(Body, Place0, Place) :-
    ( Body = [_|_] ; Body == [] ; Body == {} ; string(Body) ), !,
    arg(1, Place0, From), arg(2, Place0, To),
    Place = term_position(From, To, From, From, [From-From, Place0]).
body_place(_, From-To, Place) :- !, Place = term_position(From, To, From, To, [To-To, To-To]).
body_place(_, term_position(From, To, NameFrom, NameTo, Args0), Place) :- !,
    Place = term_position(From, To, NameFrom, NameTo, Args),
    append(Args0, [To-To, To-To], Args).
body_place(_, _, _).

added(At, term_position(At, At, At, At, [At-At, At-At])).

grammar_control((A, B), A, B).
grammar_control((A ; B), A, B).
grammar_control('|'(A, B), A, B).
grammar_control((A -> B), A, B).
grammar_control((A *-> B), A, B).

/* The places of the parts of a compound, and its place with new ones. */
within(Place, _, _, _) :- var(Place), !.
within(parentheses_term_position(From, To, Place0), Old, New, Place) :- !,
    Place = parentheses_term_position(From, To, Place1),
    within(Place0, Old, New, Place1).
within(term_position(From, To, NameFrom, NameTo, Old), Old, New, Place) :- !,
    Place = term_position(From, To, NameFrom, NameTo, New).
within(_, _, _, _).

expand_goal(Goal, Expanded) :- expand_goal(Goal, _, Expanded, _).
expand_goal(Goal0, Place, Expanded, NewPlace) :-
    (   nonvar(Goal0), acyclic_term(Goal0)
    ->  '$expansion_hooks'(Module, _, Hooks),
        goal(Goal0, Place, Goal, NewPlace, in(Module, Hooks, true), [], [], _)
    ;   Goal = Goal0, NewPlace = Place
    ),
    Expanded = Goal.

/* The condition of a part of a text. */
'$condition'(Module, Hooks, Goal0) :-
    goal(Goal0, _, Goal, _, in(Module, Hooks, true), [], [], _),
    (   current_prolog_flag(sandboxed_load, true) -> '$safely'(Module:Goal) ; call(Module:Goal)   ).

/* Nothing rewrites a sandboxed text that is not safe itself. */
asked(Hook) :-
    (   current_prolog_flag(sandboxed_load, true) -> '$safe_hook'(Hook) ; true   ),
    call(Hook).

/* Clauses that an expansion needs besides what it returns belong to the text
 * that is being loaded. */
compile_aux_clauses(Clauses) :- '$load_clauses'(Clauses).

/* What is known of a variable while a goal is rewritten. */
var_property(Var, Property) :- var(Var), variable_property(Property, Var).
variable_property(fresh(Fresh), Var) :-
    (   nb_current('$seen', Seen), term_variables(Seen, Vars), same_member(Var, Vars)
    ->  Fresh = false
    ;   Fresh = true
    ).
variable_property(singleton(Single), Var) :-
    (   nb_current('$term', Term), occurrences(Term, Var, 0, 1) -> Single = true
    ;   Single = false
    ).
variable_property(name(Name), Var) :-
    nb_current('$variable_names', Names), named(Names, Var, Name).
named([Name0=Var0|Names], Var, Name) :-
    (   Var0 == Var -> Name = Name0 ; named(Names, Var, Name)   ).
occurrences(Term, Var, N0, N) :-
    (   Term == Var -> N is N0+1
    ;   compound(Term), arg(1, Term, _) -> Term =.. [_|Terms], occurrences_in(Terms, Var, N0, N)
    ;   N = N0
    ).
occurrences_in([], _, N, N).
occurrences_in([Term|Terms], Var, N0, N) :-
    occurrences(Term, Var, N0, N1), occurrences_in(Terms, Var, N1, N).

/* What a text is loaded from comes before a source that is only read, but the
 * place is that of the last term that was read. '$reading' has it as
 * File:Line, as none if the source has no name, or as [] if none is read. */
prolog_load_context(module, Module) :- '$current_source_module'(Module).
prolog_load_context(source, File) :- text(source, File).
prolog_load_context(file, File) :- text(file, File).
prolog_load_context(stream, Stream) :- '$load_context'(stream, Stream).
prolog_load_context(directory, Directory) :-
    (   '$load_context'(directory, Directory0) -> Directory = Directory0
    ;   nb_current('$reading', File:_), file_directory_name(File, Directory)
    ).
prolog_load_context(dialect, Dialect) :- current_prolog_flag(emulated_dialect, Dialect).
prolog_load_context(term_position, Position) :-
    (   nb_current('$reading', Place), Place \== []
    ->  Place = _:Line, Position = '$stream_position'(0, Line, 0, 0)
    ;   '$load_context'(term_position, Position)
    ).
prolog_load_context(script, false).
prolog_load_context(reload, true) :- '$load_context'(reload, true).
prolog_load_context(variable_names, Names) :-
    (   nb_current('$variable_names', Known) -> Names = Known ; Names = []   ).
prolog_load_context(term, Term) :-
    (   nb_current('$term', Known) -> Term = Known
    ;   '$load_context'(source, _), Term = []
    ).

text(Key, File) :-
    (   '$load_context'(Key, File0) -> File = File0 ; nb_current('$reading', File:_)   ).
