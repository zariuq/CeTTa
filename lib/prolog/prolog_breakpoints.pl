/* A clause site is identified by its ordinal among source observations
 * of this particular clause reference. The paths, including the end
 * marker, are interpreted against the layout from clause_info/4.
 * Instruction names are SWI debugger data only. */
:- module(prolog_breakpoints, [set_breakpoint/4, set_breakpoint/5, delete_breakpoint/1,
                               breakpoint_property/2, set_breakpoint_condition/2,
                               spy/1,nospy/1,nospyall/0,
                               '$break_pc'/3, '$fetch_vm'/4, '$clause_term_position'/3]).
:- meta_predicate spy(:), nospy(:).
:- use_module(library(prolog_clause), []).
:- autoload(library(lists), [member/2, memberchk/2, nth0/3, nth1/3, reverse/2, last/2]).
:- autoload(library(error), [must_be/2, domain_error/2, existence_error/2]).
:- dynamic point/7, guard/4.
:- thread_local inspecting/0.

% Character offsets count from the start of the source file. The owner
% distinguishes two inclusions of the same text. Keep the exact occurrence
% even when another clause has identical text.
set_breakpoint(File, Line, Char, Id) :- set_breakpoint(File, File, Line, Char, Id).
set_breakpoint(Owner, File, Line, Char, Id) :-
    must_be(atom,Owner), must_be(atom,File), must_be(integer,Line),
    findall(At-R, source_clause(Owner,File,Line,At,R), Candidates),
    keysort(Candidates, Ordered), last(Ordered, _-Ref),
    prolog_clause:clause_info(Ref,File,Layout,_),
    once(( '$break_pc'(Ref,_,End), '$clause_term_position'(Ref,End,Path),
           range(Path,Layout,Place), arg(2,Place,To), Char =< To,
           arg(1,Place,From), Length is To-From )),
    source_position(Ref, Path, Position),
    with_mutex('$breakpoints',sig_atomic(install(Ref,Position,File,Line,From,Length,Id))).

source_clause(Owner, File, Line, At, Ref) :-
    source_file(M:Head, Owner), nth_clause(M:Head,_,Ref),
    clause_property(Ref,source(Owner)), clause_property(Ref,file(File)),
    clause_property(Ref,line_count(At)), At =< Line.

% An initial equation may have been absorbed by the head for the source
% view. The search machine keeps the original place in its body.
source_position(_, exit, exit) :- !.
source_position(_, [1], entry) :- !.
source_position(Ref, Path, Position) :-
    clause_property(Ref,predicate(M:N/A)), functor(Head,N,A), clause(M:Head,Body,Ref),
    reverse(Path,Backward), places(Body,none,[],last,[2],Places,[]),
    nth1(Position,Places,site(Backward,_)), !.

install(Ref, Position, File, Line, From, Length, Id) :-
    ( point(Old,Ref,Position,_,_,_,_) -> Id=Old
    ; flag('$breakpoint_id',I,I+1), Id is I+1,
      '$observe_clause'(Ref,true),
      asserta(point(Id,Ref,Position,File,Line,From,Length))
    ).

live_point(Id, Ref, Site, File, Line, From, Length) :-
    point(Id,Ref,Site,File,Line,From,Length), \+ clause_property(Ref,erased).

breakpoint_property(Id,file(File)) :- live_point(Id,_,_,File,_,_,_).
breakpoint_property(Id,line_count(Line)) :- live_point(Id,_,_,_,Line,_,_).
breakpoint_property(Id,character_range(Start,Length)) :- live_point(Id,_,_,_,_,Start,Length).
breakpoint_property(Id,clause(Ref)) :- live_point(Id,Ref,_,_,_,_,_).
breakpoint_property(Id,condition(Cond)) :- live_point(Id,_,_,_,_,_,_), guard(Id,Cond,_,_).

required(Id,Ref) :-
    ( live_point(Id,Ref,_,_,_,_,_) -> true ; existence_error(breakpoint,Id) ).

delete_breakpoint(Id) :-
    with_mutex('$breakpoints',sig_atomic(remove(Id))).

remove(Id) :-
    required(Id,Ref),
    retractall(guard(Id,_,_,_)), retractall(point(Id,_,_,_,_,_,_)),
    ( point(_,Ref,_,_,_,_,_) -> true
    ; '$observe_clause'(Ref,false) ).

% A predicate stop precedes selection, even on a failed lookup. Source
% breakpoints remain attached to their individual clause occurrences.
spy(Spec) :- '$spy_spec'(Spec,all),set_prolog_flag(debug,true).
nospy(Spec) :- '$spy_spec'(Spec,off).
nospyall :- '$clear_spies'.

'$spy_spec'(Spec,Scope) :-
    strip_module(Spec,M,PI),
    ( var(PI) -> throw(error(instantiation_error,_))
    ; is_list(PI) -> forall(member(Item,PI),'$spy_spec'(M:Item,Scope))
    ; PI=F/A -> select_head(M,F,A,Scope)
    ; PI=F//A -> must_be(nonneg,A),B is A+2,select_head(M,F,B,Scope)
    ; atom(PI) -> findall(A,current_predicate(M:PI/A),Arities),
      ( Arities=[],Scope\==off -> existence_error(procedure,M:PI)
      ; forall(member(A,Arities),select_head(M,PI,A,Scope)) )
    ; domain_error(predicate_indicator,PI) ).

select_head(M,F,A,Scope) :-
    must_be(atom,F),must_be(nonneg,A),functor(H,F,A),
    '$spy_point'(M:H,Scope).

% Parse once in the defining module. The condition and its named
% arguments are copied together for each hit, with fresh local variables.
set_breakpoint_condition(Id, Cond) :-
    required(Id,Ref), clause_property(Ref,module(M)),
    prolog_clause:clause_info(Ref,_,_,Slots),
    read_term_from_atom(Cond,Goal,[module(M),variable_names(Names)]),
    condition_slots(Names, Slots, Links),
    with_mutex('$breakpoints',transaction(
        ( required(Id,Ref), retractall(guard(Id,_,_,_)),
          assertz(guard(Id,Cond,M:Goal,Links)) ))).

condition_slots([],_,[]).
condition_slots([Name=Var|Names], Slots, Links) :-
    ( arg(N, Slots, Name) -> Links = [N=Var|Rest] ; Links = Rest ),
    condition_slots(Names, Slots, Rest).

live_values([], _).
live_values([N=Var|Rest], Frame) :-
    prolog_frame_attribute(Frame,argument(N),Var),
    live_values(Rest, Frame).

applies(Id,Frame) :-
    ( guard(Id,_,Goal,Links) -> live_values(Links,Frame), once(Goal) ; true ).

% Head entry stops at the first visible call. The frame of the
% pending call is distinct from the clause frame holding the slots.
at_site(Ref,Position,Parent) :-
    point(Id,Ref,At,_,_,_,_),
    ( At == Position -> true ; At == entry, Position == 1 ),
    applies(Id,Parent).

'$breakpoint_event'(Ref,Position,Frame,Parent,Choice,Action) :-
    ( inspecting -> Action = leap
    ; setup_call_cleanup(asserta(inspecting,Mark),
          ( Position = step(Port) ->
              ( displayed(Port,Frame) -> ask(Port,Frame,Choice,Action)
              ; Action = continue )
          ; Position == spy -> ask(call,Frame,Choice,Action)
          ; at_site(Ref,Position,Parent) ->
              ( Position == exit -> Port = exit ; Port = call ),
              ask(Port,Frame,Choice,Action)
          ; Action = leap
          ), erase(Mark))
    ).

displayed(Port,Frame) :-
    functor(Port,Name,_),
    visible(?(Name)),
    prolog_skip_level(Skip,Skip),
    ( Skip == very_deep -> true
    ; Skip == redo_in_skip -> true
    ; prolog_frame_attribute(Frame,level,Level), Level =< Skip
    ).

ask(Port,Frame,Choice,Action) :-
    ( current_predicate(user:prolog_trace_interception/4),
      user:prolog_trace_interception(Port,Frame,Choice,Reply) -> true
    ; prompt_action(Port,Frame,Reply)
    ),
    ( Reply == abort -> abort
    ; Reply == halt -> halt
    ; Reply == nodebug -> set_prolog_flag(debug,false), Action = leap
    ; memberchk(Reply,[leap,continue,skip,retry,ignore,fail,up]) -> Action = Reply
    ; ( Reply = retry(_) ; Reply = skip(_) ) -> Action = Reply
    ; domain_error(trace_action,Reply)
    ).

prompt_action(Port,Frame,Reply) :-
    prolog_frame_attribute(Frame,goal,Goal),
    prolog_frame_attribute(Frame,level,Level),
    functor(Port,Name,_),
    ( label(Name,Word) -> Label = Word ; Label = Port ),
    format(user_error,'   ~w: (~d) ~q',[Label,Level,Goal]),
    ( leash(?(Name)) ->
        format(user_error,' ? ',[]), flush_output(user_error),
        prompt_key(Port,Frame,Reply)
    ; nl(user_error),flush_output(user_error), Reply = continue
    ).

label(call,'Call').
label(exit,'Exit').
label(fail,'Fail').
label(redo,'Redo').
label(unify,'Unify').

prompt_key(Port,Frame,Reply) :-
    get_single_char(Key),
    ( key(Key,Action) -> confirm(Action,Port,Frame,Reply)
    ; format(user_error,'~n~w~n',['c creep, l leap, n nodebug, s skip, u up, i ignore, f fail, r retry, a abort']),
      prompt_action(Port,Frame,Reply)
    ).

confirm(retry,call,_,continue) :- !,
    format(user_error,"Can't retry at this port~n",[]).
confirm(retry,_,Frame,retry) :- !,
    prolog_frame_attribute(Frame,predicate_indicator,PI),
    prolog_frame_attribute(Frame,level,Level),
    format(user_error,'retry~nretry ~q at level ~d~n',[PI,Level]).
confirm(Action,_,_,Action) :-
    ( Action == continue -> Word = creep
    ; Action == nodebug -> Word = 'no debug'
    ; Word = Action ),
    format(user_error,'~w~n',[Word]).

key(0'l,leap).
key(0'n,nodebug).
key(0'c,continue).
key(10,continue).
key(13,continue).
key(32,continue).
key(0's,skip).
key(0'u,up).
key(0'i,ignore).
key(0'f,fail).
key(0'r,retry).
key(0'a,abort).
key(0'e,halt).
key(-1,abort).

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
    ( current_prolog_flag(optimise_unify,true), '$clause_neck'(Ref,':-') -> Initial = Head
    ; Initial = none ),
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
    ;   G = (X=_), slot(X,Slots,I) -> Label = b_unify_var(I)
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
