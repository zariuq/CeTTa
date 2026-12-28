/* Goals, heads and bodies as terms: conjunctions as lists, indicators as heads, goals with more
 * arguments, and the goals that a body calls. */
:- module(prolog_code, [
    comma_list/2, semicolon_list/2, mkconj/3, mkdisj/3, is_control_goal/1, is_predicate_indicator/1,
    pi_head/2, head_name_arity/3, most_general_goal/2, extend_goal/3, predicate_label/2,
    predicate_sort_key/2, body_term_calls/2]).
:- autoload(library(error), [must_be/2, type_error/2, instantiation_error/1]).
:- autoload(library(lists), [append/3]).
:- meta_predicate body_term_calls(:, -).

/* prolog_predicate_name(+Head, -Name): a tool may have its own name for a predicate. */
:- multifile user:prolog_predicate_name/2.
:- dynamic user:prolog_predicate_name/2.

/* comma_list(?Conjunction, ?List) */
comma_list(Conjunction, List) :- parts(Conjunction, ',', List, []).
semicolon_list(Disjunction, List) :- parts(Disjunction, ';', List, []).

/* An unknown part stands for one element or for several. Where nothing comes behind it, it takes all
 * that is left. */
parts(Term, Functor, List, Rest) :-
    (   var(Term) -> List = [Part|Parts], unknown(Rest, Parts, Part, Term, Functor)
    ;   functor(Term, Functor, 2)
    ->  arg(1, Term, A), arg(2, Term, B),
        parts(A, Functor, List, Between), parts(B, Functor, Between, Rest)
    ;   List = [Term|Rest]
    ).

unknown(Rest, Parts, Part, Term, Functor) :- Rest == [], nonvar(Parts), !,
    ( Parts == [] -> Term = Part ; longer(Part, Parts, Rest, Term, Functor) ).
unknown(Rest, Rest, Part, Part, _).
unknown(Rest, Parts, Part, Term, Functor) :- longer(Part, Parts, Rest, Term, Functor).

longer(Part, Parts, Rest, Term, Functor) :-
    Term =.. [Functor, Part, Others], parts(Others, Functor, Parts, Rest).

/* Two bodies as one. A part that is always true, or never, is left out. */
mkconj(A, B, Conjunction) :-
    ( B == true -> Conjunction = A ; A == true -> Conjunction = B ; joined(A, ',', B, Conjunction) ).
mkdisj(A, B, Disjunction) :-
    ( never(B) -> Disjunction = A ; never(A) -> Disjunction = B ; joined(A, ';', B, Disjunction) ).
never(Goal) :- ( Goal == false ; Goal == fail ), !.

joined(A, Functor, B, Joined) :-
    (   nonvar(A), functor(A, Functor, 2)
    ->  arg(1, A, First), arg(2, A, Others),
        Joined =.. [Functor, First, Joined1], joined(Others, Functor, B, Joined1)
    ;   Joined =.. [Functor, A, B]
    ).

is_control_goal(Goal) :- nonvar(Goal), ( parts_of_control(Goal, _) -> true ; Goal = (_|_) ).

is_predicate_indicator(Indicator) :- var(Indicator), !, instantiation_error(Indicator).
is_predicate_indicator(Module:Indicator) :- !,
    atom(Module), nonvar(Indicator), is_predicate_indicator(Indicator).
is_predicate_indicator(Name/Arity) :- !, atom(Name), integer(Arity), Arity >= 0.
is_predicate_indicator(Name//Arity) :- atom(Name), integer(Arity), Arity >= 0.

/* pi_head(?Indicator, ?Head) */
pi_head(Indicator, Head) :- var(Indicator), !, head_pi(Head, Indicator).
pi_head(Indicator, Head) :- Indicator = Module:Plain, !,
    ( Head = Module:Goal -> pi_head(Plain, Goal) ; type_error(predicate_indicator, Indicator) ).
pi_head(Name/Arity, Head) :- !, head_name_arity(Head, Name, Arity).
pi_head(Name//Arity, Head) :- !,
    (   nonvar(Arity) -> All is Arity+2, head_name_arity(Head, Name, All)
    ;   head_name_arity(Head, Name, All), Arity is All-2
    ).
pi_head(Indicator, _) :- type_error(predicate_indicator, Indicator).

head_pi(Head, _) :- var(Head), !, instantiation_error(Head).
head_pi(Module:Head, Indicator) :- !, Indicator = Module:Plain, head_pi(Head, Plain).
head_pi(Head, Name/Arity) :- head_name_arity(Head, Name, Arity).

/* Like functor/3, but for goals only. One without arguments is an atom. */
head_name_arity(Head, Name, Arity) :-
    (   compound(Head) -> compound_name_arity(Head, Name, Arity)
    ;   atom(Head) -> Name = Head, Arity = 0
    ;   nonvar(Head) -> type_error(callable, Head)
    ;   Arity == 0, nonvar(Name)
    ->  ( ( atom(Name) ; Name == [] ) -> Head = Name ; type_error(atom, Name) )
    ;   compound_name_arity(Head, Name, Arity)
    ).

most_general_goal(Goal, General) :- ( var(Goal) ; atom(Goal) ), !, General = Goal.
most_general_goal(Module:Goal, General) :- !, General = Module:Plain, most_general_goal(Goal, Plain).
most_general_goal(Goal, General) :-
    compound_name_arity(Goal, Name, Arity), compound_name_arity(General, Name, Arity).

/* extend_goal(+Goal, +Arguments, -Longer) */
extend_goal(Goal, Extra, Longer) :- var(Goal), !, Longer =.. [call, Goal|Extra].
extend_goal(Module:Goal, Extra, Longer) :- !, Longer = Module:Plain, extend_goal(Goal, Extra, Plain).
extend_goal(Goal, Extra, Longer) :- atom(Goal), !, Longer =.. [Goal|Extra].
extend_goal(Goal, Extra, Longer) :-
    compound_name_arguments(Goal, Name, Args0), append(Args0, Extra, Args), !,
    compound_name_arguments(Longer, Name, Args).

/* A name for messages. The module of a predicate that everybody sees is left out. */
predicate_label(Indicator, Label) :-
    must_be(ground, Indicator), pi_head(Indicator, Head),
    ( user:prolog_predicate_name(Head, Label0) -> Label = Label0 ; label(Indicator, Label) ).

label(Module:Indicator, Label) :- !,
    Indicator \= _:_, label(Indicator, Plain),
    ( ( Module == user ; Module == system ) -> Label = Plain ; atomic_list_concat([Module, :, Plain], Label) ).
label(Name/Arity, Label) :- atomic_list_concat([Name, /, Arity], Label).
label(Name//Arity, Label) :- atomic_list_concat([Name, //, Arity], Label).

predicate_sort_key(Indicator, Key) :-
    (   var(Indicator) -> instantiation_error(Indicator)
    ;   Indicator = _:Plain -> predicate_sort_key(Plain, Key)
    ;   ( Indicator = Name/_ ; Indicator = Name//_ ) -> Key = Name
    ).

/* body_term_calls(:Body, -Goal): the body itself, and what is called in it. A goal of another module
 * than that of the body has its module before it. */
body_term_calls(Spec, Goal) :- in_module(Spec, user, Module, Body), called(Body, Module, Module, Goal).

in_module(Goal, Module0, Module, Plain) :-
    (   nonvar(Goal), Goal = Module1:Goal1 -> in_module(Goal1, Module1, Module, Plain)
    ;   Module = Module0, Plain = Goal
    ).

calls(Spec, Module0, Context, Goal) :-
    in_module(Spec, Module0, Module, Body), called(Body, Module, Context, Goal).

called(Body, Module, Context, Goal) :- ( Module == Context -> Goal = Body ; Goal = Module:Body ).
called(Body, Module, Context, Goal) :-
    callable(Body), goals_of(Body, Module, Goals), Goals \== [],
    member_of(Goals, Part), calls(Part, Module, Context, Goal).

/* The last one leaves no choice. */
member_of([Goal|Goals], Part) :- ( Goals == [] -> Part = Goal ; Part = Goal ; member_of(Goals, Part) ).

goals_of(Body, Module, Goals) :-
    (   parts_of_control(Body, Goals0) -> Goals = Goals0
    ;   calls_unknown(Body) -> Goals = []
    ;   ( atom(Module) -> M = Module ; M = user ), predicate_property(M:Body, meta_predicate(Spec))
    ->  functor(Spec, _, Arity), meta_goals(1, Arity, Spec, Body, Goals)
    ;   Goals = []
    ).

parts_of_control((A, B), [A, B]).
parts_of_control((A;B), [A, B]).
parts_of_control((A->B), [A, B]).
parts_of_control((A*->B), [A, B]).
parts_of_control(\+A, [A]).

/* A variable that is called has been told already. */
calls_unknown(Body) :- functor(Body, call, _), arg(1, Body, Goal), unknown_goal(Goal).
unknown_goal(Goal) :- ( var(Goal) -> true ; Goal = Module:Plain, atom(Module), unknown_goal(Plain) ).

/* The arguments that are goals, with as many arguments more as they get. */
meta_goals(I, Arity, Spec, Body, Goals) :-
    (   I > Arity -> Goals = []
    ;   arg(I, Spec, Mode), arg(I, Body, Arg), Next is I+1,
        (   missing(Mode, N)
        ->  length(Extra, N), Goals = [Goal|Others], longer_goal(Extra, Arg, Goal)
        ;   Goals = Others
        ),
        meta_goals(Next, Arity, Spec, Body, Others)
    ).
missing(Mode, N) :- ( integer(Mode) -> N = Mode ; Mode == (//), N = 2 ).
longer_goal([], Goal, Goal) :- !.
longer_goal(Extra, Arg, Goal) :- extend_goal(Arg, Extra, Goal).
