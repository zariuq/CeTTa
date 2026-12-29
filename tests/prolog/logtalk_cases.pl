% Read the Logtalk harness as data. The test goal, postcondition and
% options are emitted together so their variables remain shared. Text
% passed to read/1 or read_term/3 is left for the tested Prolog reader.
:- op(600,fy,^^).
:- op(600,xfy,::).
:- op(700,xfx,=~=).
:- set_prolog_flag(iso,true).
:- set_prolog_flag(double_quotes,codes).

prepare :-
    current_prolog_flag(argv,[Input]),
    setup_call_cleanup(open(Input,read,S),read_source(S,Terms),close(S)),
    setup_call_cleanup(open('support.pl',write,Out),write_program(Out,Terms),close(Out)),
    setup_call_cleanup(open('cases.tsv',write,Cases),write_cases(Cases,Terms),close(Cases)).

% SWI reads "- 42" as a compound even in ISO mode. Keep the token
% boundary for the target reader. The argument in "-(42)" ends before
% the closing parenthesis and must remain a compound.
read_declaration(S,T) :-
    read_term(S,Raw,[syntax_errors(error),subterm_positions(Pos)]),
    ( sub_term(X,Raw), compound(X), X= -N, number(N) ->
        signs(Pos,Raw,T)
    ; T=Raw ).

signs(term_position(_,E,_,_,[_-E]),-N,'$lt_signed_token'(N)) :- number(N),!.
signs(term_position(_,_,_,_,Ps),T,U) :- !,
    T=..[F|Xs],maplist(signs,Ps,Xs,Ys),U=..[F|Ys].
signs(parentheses_term_position(_,_,P),T,U) :- !,signs(P,T,U).
signs(brace_term_position(_,_,P),{T},{U}) :- !,signs(P,T,U).
signs(list_position(_,_,Ps,End),T,U) :- !,signs_list(Ps,End,T,U).
signs(_,T,T).

signs_list([],none,[],[]) :- !.
signs_list([],End,T,U) :- !,signs(End,T,U).
signs_list([P|Ps],End,[X|Xs],[Y|Ys]) :- signs(P,X,Y),signs_list(Ps,End,Xs,Ys).

read_source(S,Terms) :-
    read_declaration(S,T),
    ( T == end_of_file -> Terms=[]
    ; T = (:- op(P,A,N)) -> op(P,A,N),Terms=[T|Rest],read_source(S,Rest)
    ; T = (:- if(Condition)) ->
        read_branch(S,First,End),
        ( End==else -> read_branch(S,Second,endif)
        ; End=elif(Other) ->
            read_branch(S,Middle,endif),
            ( enabled(Other) -> Second=Middle ; Second=[] )
        ; End==endif -> Second=[] ),
        ( enabled(Condition) -> Chosen=First ; Chosen=Second ),
        read_source(S,Rest),append(Chosen,Rest,Terms)
    ; Terms=[T|Rest],read_source(S,Rest)
    ).

read_branch(S,Terms,End) :-
    read_declaration(S,T),
    ( T=(:- D), (D==else;D==endif;D=elif(_)) -> Terms=[],End=D
    ; T==end_of_file -> throw(unterminated_conditional)
    ; Terms=[T|Rest],read_branch(S,Rest,End)
    ).

% Conditional compilation concerns the backend being tested. Never
% use the parsing process to decide a goal in the input.
enabled((A,B)) :- !, enabled(A),enabled(B).
enabled((A;B)) :- !, (enabled(A);enabled(B)).
enabled(\+G) :- !, \+enabled(G).
enabled(catch(G,_,fail)) :- !, enabled(G).
enabled({G}) :- !,enabled(G).
enabled(current_logtalk_flag(prolog_dialect,D)) :- !,D=cetta.
enabled(current_logtalk_flag(coinduction,S)) :- !,S=supported.
enabled(current_prolog_flag(occurs_check,_)) :- !,fail.
enabled(current_op(_,_, '|')) :- !,fail.
enabled(1^true) :- !,fail.
enabled(os::operating_system_type(OS)) :- !,OS=unix.
enabled(A==B) :- !,A==B.
enabled(C) :- throw(unknown_conditional(C)).

% Object messages in these tests either name a harness operation or
% invoke the underlying Prolog dialect explicitly.
lower(X,X) :- var(X),!.
lower({open(Path,Mode,S,Opts)},open('locked/absent',Mode,S,Opts)) :- Path=='/no_write_permission',!.
lower({open(Path,Mode,S,Opts)},open('missing/dir/absent',Mode,S,Opts)) :- Path=='/foo/bar/no_write_permission',!.
lower({Goal},Goal) :- !.
lower(^^Goal,Plain) :- !, harness(Goal,Plain).
lower(user::Goal,Goal) :- !.
lower(list::member(X,L),lt_member(X,L)) :- !.
lower(integer::between(A,B,N),lt_between(A,B,N)) :- !.
lower(os::ensure_file(P),lt_ensure_file(P)) :- !.
lower(os::operating_system_type(Kind),Kind=unix) :- !.
lower(os::shell(_),lt_unavailable(shell)) :- !.
lower((A,B),(X,Y)) :- !,lower(A,X),lower(B,Y).
lower((A;B),(X;Y)) :- !,lower(A,X),lower(B,Y).
lower((A->B),(X->Y)) :- !,lower(A,X),lower(B,Y).
lower(\+A,\+X) :- !,lower(A,X).
lower(once(A),once(X)) :- !,lower(A,X).
lower(ignore(A),(X->true;true)) :- !,lower(A,X).
lower(catch(A,B,C),catch(X,B,Y)) :- !,lower(A,X),lower(C,Y).
lower(findall(T,A,L),findall(T,X,L)) :- !,lower(A,X).
lower(bagof(T,A,L),bagof(T,X,L)) :- !,lower(A,X).
lower(setof(T,A,L),setof(T,X,L)) :- !,lower(A,X).
lower(V^G,V^P) :- !,lower(G,P).
lower(call(G),call(P)) :- !,lower(G,P).
lower(forall(A,B),lt_forall(X,Y)) :- !,lower(A,X),lower(B,Y).
lower(assertion(G),lt_assert(A)) :- !,lower(G,A).
lower(assertion(_,G),lt_assert(A)) :- !,lower(G,A).
lower(variant(X,Y),lt_variant(X,Y)) :- !.
lower(X=~=Y,lt_close(X,Y)) :- !.
lower(msort(X,Y),lt_msort(X,Y)) :- !.
lower(between(A,B,N),lt_between(A,B,N)) :- !.
lower(current_logtalk_flag(prolog_dialect,X),X=cetta) :- !.
lower(T,T).

harness(assertion(G),lt_assert(A)) :- !,lower(G,A).
harness(assertion(_,G),lt_assert(A)) :- !,lower(G,A).
harness(Goal,Plain) :-
    Goal=..[Name|Args],atom_concat(lt_,Name,New),
    maplist(harness_arg,Args,Converted),Plain=..[New|Converted].

% In ISO '[]' and [] coincide. Preserve the two characters in a
% harness text argument without changing the operand of writeq/2.
harness_arg(X,[91,93]) :- X=='[]',!.
harness_arg(X,X).

case_head(test(Name),Name,true,[]).
case_head(test(Name,Exp),Name,Exp,[]).
case_head(test(Name,Exp,Opts),Name,Exp,Opts).
case_head(succeeds(Name),Name,true,[]).
case_head(fails(Name),Name,false,[]).
case_head(throws(Name,Errors),Name,balls(Errors),[]) :- is_list(Errors),!.
case_head(throws(Name,Error),Name,ball(Error),[]).
case_head(quick_check(Name,G),Name,property(G),[]).
case_head(quick_check(Name,G,Opts),Name,property(G),Opts).

clause_parts((H :- G),H,G) :- !.
clause_parts(H,H,true).

write_program(S,Terms) :-
    forall(member(T,Terms),write_one(S,T)).

write_one(S,(:- D)) :- !,
    ( functor(D,F,1),memberchk(F,[dynamic,discontiguous,multifile]) ->
        arg(1,D,Where),local_pi(Where,PI),Decl=..[F,PI],emit(S,(:- Decl))
    ; D=op(_,_,_) -> emit(S,(:- D))
    ; true ).
write_one(S,T) :-
    clause_parts(T,H,G),
    ( H= -_ -> true
    ; case_head(H,_,_,_) -> true
    ; H==cleanup -> true
    ; permission_fixture(H) -> emit(S,(H :- lt_permissions))
    ; lower(G,Plain), (Plain==true -> emit(S,H) ; emit(S,(H :- Plain))) ).

% Private files are prepared by the runner without invoking a shell.
permission_fixture(create_no_read_permission_file).
permission_fixture(create_no_write_permission_file).
permission_fixture(create_no_append_permission_file).
permission_fixture(not_running_as_root).

% Preserve the list or conjunction whose syntax the directive tests check.
local_pi(user::PI,PI) :- !.
local_pi((A,B),(X,Y)) :- !,local_pi(A,X),local_pi(B,Y).
local_pi(L,Xs) :- is_list(L),!,maplist(local_pi,L,Xs).
local_pi(PI,PI).

emit(S,T) :-
    ( sub_term(X,T), nonvar(X), X='$lt_signed_token'(_) ->
        write_term(S,T,[quoted(true),ignore_ops(true),portray_goal(signed_token)])
    ; write_canonical(S,T) ),
    write(S,' .'),nl(S).

signed_token('$lt_signed_token'(N),_) :- write('- '),write(N).

option_goal(Opts,Key,Goal) :-
    ( member(Opt,Opts),Opt=..[Key,G] -> lower(G,Goal) ; Goal=true ).
suite_goal(Terms,Name,Goal) :-
    ( member(T,Terms),T=(Name :- _) -> Goal=Name ; Goal=true ).

post(true(G),true(P)) :- !,lower(G,P).
post(deterministic(G),deterministic(P)) :- !,lower(G,P).
post(exists(G),exists(P)) :- !,lower(G,P).
post(all(G),all(P)) :- !,lower(G,P).
post(E,E).

write_cases(S,Terms) :-
    suite_goal(Terms,condition,Requirement),
    suite_goal(Terms,setup,Setup),
    forall((member(T,Terms),clause_parts(T,H,G),
            (H= -U -> Status=disabled ; U=H,Status=active),
            case_head(U,Name,E,Opts)),
           write_case(S,Name,Status,G,E,Opts,Requirement,Setup)).

write_case(S,Name,Status,G,E,Opts,Requirement,Setup) :-
    lower(G,Body),post(E,Expected),
    option_goal(Opts,condition,Condition),
    option_goal(Opts,setup,Before),
    option_goal(Opts,cleanup,After),
    functor(E,Kind,_),
    format(S,'~w\t~w\t~w\t',[Name,Status,Kind]),
    emit(S,lt_case((Requirement,Condition),(Setup,Before),Body,Expected,After)).
