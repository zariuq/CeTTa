/* A clause site is identified by its ordinal among source observations
 * of this particular clause reference. The paths, including the end
 * marker, are interpreted against the layout from clause_info/4.
 * Instruction names are SWI debugger data only. */
:- module(prolog_breakpoints, ['$break_pc'/3, '$fetch_vm'/4, '$clause_term_position'/3]).
:- use_module(library(prolog_clause), []).
:- autoload(library(lists), [member/2, nth0/3, nth1/3, reverse/2]).
:- autoload(library(error), [must_be/2, domain_error/2]).

% A consumer usually asks for the description of the site just yielded.
% Share that observation through the current branch. Backtracking restores
% the outer observation. A saved ordinal works independently of the hint.
'$break_pc'(Ref, Start, End) :-
    sites(Ref, Sites, Slots),
    ( nb_current('$source_site',Old) -> Before = saved(Old) ; Before = none ),
    setup_call_cleanup(true, visit(Sites,Slots,Ref,Start,End), restore(Before)).

visit(Sites,Slots,Ref,Start,End) :-
    nth0(Start,Sites,site(Path,Role)), End is Start+1,
    instruction(Role, Slots, Label),
    b_setval('$source_site',site(Ref,Start,Path,Label)).
restore(none) :- nb_delete('$source_site').
restore(saved(Value)) :- b_setval('$source_site',Value).

'$fetch_vm'(Ref, Start, Next, Instruction) :-
    must_be(integer,Start),
    (   observation(Ref,Start,_,Label)
    ->  Next is Start+1, duplicate_term(Label,Instruction)
    ;   domain_error(program_counter,Start)
    ).
'$clause_term_position'(Ref, End, Path) :-
    must_be(integer,End), Start is End-1,
    (   observation(Ref,Start,Backward,_)
    ->  ( Backward == exit -> Path = exit ; reverse(Backward,Path) )
    ;   domain_error(program_counter,End)
    ).

observation(Ref, Start, Path, Label) :-
    must_be(nonvar,Ref),
    (   nb_current('$source_site',site(R,I,P,Value)), R == Ref, I == Start
    ->  Path=P, Label=Value
    ;   Start >= 0, sites(Ref,Sites,Slots), nth0(Start,Sites,site(Path,Role)),
        instruction(Role,Slots,Label)
    ).

% Path tails are shared. A rule with n calls in a conjunction needs
% linear space, even when the last call has a path of length n.
sites(Ref, [site([1],enter)|Sites], Slots) :-
    must_be(nonvar, Ref),
    clause_property(Ref, predicate(M:Name/Arity)), functor(Head,Name,Arity),
    clause(M:Head,Body,Ref), Body \== true,
    prolog_clause:slot_offsets(Head,Body,_,Slots),
    term_variables(Head,Seen),
    ( current_prolog_flag(optimise_unify,true) -> Initial = Head ; Initial = none ),
    places(Body,Initial,Seen,last,[2],Sites,[site(exit,exit)]).

% A leading binding of a whole argument can be observed at entry.
% Keep the original argument path for every remaining call.
entry_binding(X, Y, Head) :-
    var(X), nonvar(Y), compound(Head), arg(_,Head,A), A == X, !.

places(G, H, Seen, Tail, Path, Sites, Rest) :-
    (   var(G) -> Sites = [site(Path,call(call(G),Tail,Seen))|Rest]
    ;   G = (A,B)
    ->  places(A,H,Seen,more,[1|Path],Sites,Between),
        ( H \== none, ( A == true ; nonvar(A), A = (_=_) ) -> Next=H ; Next=none ),
        term_variables(A,Vars,Seen),
        places(B,Next,Vars,Tail,[2|Path],Between,Rest)
    ;   G = (A;B)
    ->  places(A,none,Seen,Tail,[1|Path],Sites,Between),
        places(B,none,Seen,Tail,[2|Path],Between,Rest)
    ;   ( G = (A->B) ; G = (A*->B) )
    ->  places(A,none,Seen,more,[1|Path],Sites,Between),
        term_variables(A,Vars,Seen),
        places(B,none,Vars,Tail,[2|Path],Between,Rest)
    ;   G = (\+ A)
    ->  places(A,none,Seen,more,[1|Path],Sites,Rest)
    ;   H \== none, G = (X=Y), ( entry_binding(X,Y,H) ; entry_binding(Y,X,H) )
    ->  Sites = Rest
    ;   Sites = [site(Path,call(G,Tail,Seen))|Rest]
    ).

range(exit, Layout, Start-End) :- !, arg(2,Layout,Start), End is Start+1.
range([], Layout, Layout).
range([I|Path], Layout, Part) :-
    children(Layout,Parts), nth1(I,Parts,Next), range(Path,Next,Part).

children(parentheses_term_position(_,_,Inner),Parts) :- children(Inner,Parts).
children(term_position(_,_,_,_,Parts), Parts).
children(brace_term_position(_,_,Inside), [Inside]).

instruction(enter, _, i_enter).
instruction(exit, _, i_exit).
instruction(call(G,Tail,Seen), Slots, Label) :-
    (   G == ! -> Label = i_cut
    ;   G == true -> Label = i_true
    ;   G == fail -> Label = i_fail
    ;   G = M:Plain, atom(M), callable(Plain)
    ->  functor(Plain,N,A),
        ( Tail == last -> Label = i_departm(M,M:N/A) ; Label = i_callm(M,M:N/A) )
    ;   functor(G,call,A), A > 0
    ->  ( A == 1 -> Label = i_call1 ; Extra is A-1, Label = i_calln(Extra) )
    ;   functor(G,N,1), check_name(N), arg(1,G,X), slot(X,Slots,I)
    ->  atom_concat(i_,N,Op), Label =.. [Op,I]
    ;   comparison(G,Slots,Seen,Op)
    ->  Label = Op
    ;   functor(G,N,A),
        ( Tail == last -> Label = i_depart(N/A) ; Label = i_call(N/A) )
    ).

check_name(var).
check_name(nonvar).
check_name(atom).
check_name(integer).
check_name(float).
check_name(number).
check_name(string).
check_name(atomic).
check_name(compound).

slot(X, Slots, I) :- var(X), member(I=V,Slots), V == X, !.

comparison(G, Slots, Seen, Op) :-
    ( G = (A=B) -> Base = b_unify
    ; G = (A==B) -> Base = b_eq
    ; G = (A\==B) -> Base = b_neq ),
    ( slot(A,Slots,I) -> X=A,Y=B ; slot(B,Slots,I), X=B,Y=A ),
    (   slot(Y,Slots,J) -> atom_concat(Base,'_vv',Name), Op =.. [Name,I,J]
    ;   atomic(Y) -> atom_concat(Base,'_vc',Name), Op =.. [Name,I,Y]
    ;   Base == b_unify, nonvar(Y),
        ( prolog_clause:same_member(X,Seen) -> Op = b_unify_var(I)
        ; Op = b_unify_firstvar(I) )
    ).
