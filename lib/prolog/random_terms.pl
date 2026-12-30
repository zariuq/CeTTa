/* Random terms, to test operations on terms with. */
:- module(random_terms, [random_term/2]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [member/2]).
:- autoload(library(option), [option/3]).
:- autoload(library(random), [random/1, random_between/3, random_member/2]).

/* random_term(-Term, +Options): Options is a list or a dict. By default it is
 *
 *     depth(5), depth_decay(0.5)      how deep a term can be, and how much rarer a compound term is
 *                                     with each level
 *     max_arity(3), p_zero_arity(0.1) the arguments of a compound term, and how often it has none
 *     functors([f,g,h,p,q])           the names of compound terms
 *     atoms([a,b,c]), max_int(100)    atoms, texts of strings, and the size of numbers
 *     w_leaf(10), w_compound(50)      the weights of an atomic term or variable and of a compound term,
 *     w_share(30), w_copy(15)         of a term that is there already, as itself or as a copy,
 *     w_cycle(15)                     and of the term around, which makes the term cyclic
 *     w_var(10), w_atom(10), w_int(10), w_float(10), w_rational(10), w_string(10) */
random_term(Term, Options) :-
    ( is_dict(Options) -> dict_options(Options, List) ; must_be(list, Options), List = Options ),
    settings([depth-5, depth_decay-0.5, max_arity-3, p_zero_arity-0.1, functors-[f,g,h,p,q],
                   atoms-[a,b,c], max_int-100, w_leaf-10, w_share-30, w_copy-15, w_cycle-15, w_compound-50,
                   w_var-10, w_atom-10, w_int-10, w_float-10, w_rational-10, w_string-10], List, Values),
    Settings =.. [s|Values],
    forall(( member(Place, [1,3,7]), arg(Place, Settings, Value) ), must_be(nonneg, Value)),
    term(0, [], Settings, [], _, Term0), Term = Term0.

settings([], _, []).
settings([Name-Default|More], Options, [Value|Values]) :-
    Option =.. [Name,Value], option(Option, Options, Default),
    settings(More, Options, Values).

/* term(+Level, +Around, +Settings, +Made0, -Made, -Term): Around has the terms that Term will be part of,
 * and Made the finished ones. */
term(Level, Around, S, Made0, Made, Term) :-
    S = s(Depth,Decay,_,_,_,_,_,Leaf,Share,Copy,Cycle,Compound,_,_,_,_,_,_),
    ( Level < Depth -> Deeper is Compound*Decay**Level ; Deeper = 0 ),
    ( Made0 == [] -> Again = 0, Twice = 0 ; Again = Share, Twice = Copy ),
    ( Around == [] -> Round = 0 ; Round = Cycle ),
    chosen([leaf-Leaf,share-Again,copy-Twice,cycle-Round,compound-Deeper], leaf, Shape),
    shaped(Shape, Level, Around, S, Made0, Made, Term).

shaped(leaf, _, _, S, Made, Made, Term) :-
    S = s(_,_,_,_,_,Atoms,Max,_,_,_,_,_,Var,Atom,Int,Float,Rational,String),
    chosen([var-Var,atom-Atom,int-Int,float-Float,rational-Rational,string-String], var, Kind),
    leaf(Kind, Atoms, Max, Term).
shaped(share, _, _, _, Made, Made, Term) :- random_member(Term, Made).
shaped(copy, _, _, _, Made, Made, Term) :- random_member(Old, Made), duplicate_term(Old, Term).
shaped(cycle, _, Around, _, Made, Made, Term) :- random_member(Term, Around).
shaped(compound, Level, Around, S, Made0, [Term|Made], Term) :-
    S = s(_,_,MaxArity,Zero,Functors,_,_,_,_,_,_,_,_,_,_,_,_,_),
    random_member(Name, Functors), random(F),
    ( ( F < Zero ; MaxArity =:= 0 ) -> Arity = 0 ; random_between(1, MaxArity, Arity) ),
    compound_name_arity(Term, Name, Arity), Next is Level+1,
    arguments(0, Arity, Term, Next, [Term|Around], S, Made0, Made).
arguments(Arity, Arity, _, _, _, _, Made, Made) :- !.
arguments(I0, Arity, Term, Level, Around, S, Made0, Made) :-
    I is I0+1, term(Level, Around, S, Made0, Made1, Argument), arg(I, Term, Argument),
    arguments(I, Arity, Term, Level, Around, S, Made1, Made).

leaf(var, _, _, _).
leaf(atom, Atoms, _, Atom) :- random_member(Atom, Atoms).
leaf(string, Atoms, _, String) :- random_member(Atom, Atoms), atom_string(Atom, String).
leaf(int, _, Max, Int) :- Least is -Max, random_between(Least, Max, Int).
leaf(float, _, Max, Float) :- Least is -100*Max, Most is 100*Max, random_between(Least, Most, N), Float is N/100.0.
leaf(rational, _, Max, Rational) :-
    Least is -Max, random_between(Least, Max, Above), Most is max(1, Max), random_between(1, Most, Below),
    Rational is Above rdiv Below.

/* One of the alternatives by its weight, and Otherwise if none has any. */
chosen(Alternatives, Otherwise, Chosen) :-
    total(Alternatives, 0, Total),
    ( Total > 0 -> random(F), Place is F*Total, at(Alternatives, Place, Otherwise, Chosen) ; Chosen = Otherwise ).
total([], Total, Total).
total([_-W|More], Total0, Total) :- Total1 is Total0+W, total(More, Total1, Total).
at([], _, Chosen, Chosen).
at([Name-W|More], Place, Before, Chosen) :-
    (   W =< 0 -> at(More, Place, Before, Chosen)
    ;   Place < W -> Chosen = Name
    ;   Rest is Place-W, at(More, Rest, Name, Chosen)
    ).
