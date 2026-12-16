% Read Ciao assertions as data in a separate session. The tests themselves
% start with the operator table of the profile being measured.
prepare :-
    op(1195,fx,test), op(1160,xfx,#), op(1120,xfx,=>), op(600,xfy,:),
    open('data.pl',read,In), open('program.pl',write,Out), open(cases,write,Cases),
    repeat, read(In,T),
    ( T == end_of_file -> !
    ; translate(T,Out,Cases) -> fail
    ; throw(invalid_case(T))
    ),
    close(In), close(Out), close(Cases).

translate((:- test('#'(Body,Description))),_,Cases) :- !,
    ( Body = '=>'(G,Post+Props) -> true
    ; Body = (G+Props) -> Post=true
    ; Body = '=>'(G,Post) -> Props=not_fails
    ; G=Body, Post=true, Props=not_fails
    ),
    ( G = ':'(Head,Cond) ->
        (Cond = (Pre+Ps) -> true ; Pre=Cond, Ps=Props)
    ; Head=G, Pre=true, Ps=Props
    ),
    ( Head = F/Arity -> functor(Goal,F,Arity) ; Goal=Head, functor(Goal,F,_) ),
    write(Cases,F), put_code(Cases,9),
    atom_codes(Label,Description), write(Cases,Label), put_code(Cases,9),
    ( property(Ps,user_output(Cs)) -> write(Cases,Cs) ; true ),
    put_code(Cases,9), emit(Cases,run_case(Pre,Goal,Post,Ps)).
translate((:- dynamic(X)),Out,_) :- !, emit(Out,(:- dynamic(X))).
translate((:- discontiguous(X)),Out,_) :- !, emit(Out,(:- discontiguous(X))).
translate((:- _),_,_) :- !.
% Ciao supplies two dummy clauses when character conversion is absent.
translate((Head :- _),_,_) :-
    (Head=char_conversion(_,_) ; Head=current_char_conversion(_,_)), !.
translate(T,Out,_) :- emit(Out,T).

emit(Out,T) :- write_canonical(Out,T), put_code(Out,32), put_code(Out,46), nl(Out).

property((A,B),X) :- !, (property(A,X) ; property(B,X)).
property(X,X).

run_case(Pre,Goal,Post,Props) :-
    once(Pre),
    (property(Props,setup(S)) -> once(S) ; true),
    once_port_reify(Goal,Port),
    (property(Props,cleanup(C)) -> once(C) ; true),
    ( property(Props,exception(E)) -> Expected=except(E)
    ; property(Props,fails) -> Expected=bad
    ; Expected=ok
    ),
    ( Port=Expected, call(Post) -> true
    ; write_canonical(user_error,observed(Port,Goal)), nl(user_error), halt(4)
    ).

% Library operations used by the upstream tests. The host attaches pipes
% to both standard streams and opens files relative to the test directory.
once_port_reify(G,P) :- catch((call(G) -> P=ok ; P=bad), E, P=except(E)).
port_call(ok).
port_call(except(E)) :- throw(E).
pipe(R,W) :- current_input(R), current_output(W).
absolute_file_name(X,X).
near(X,Y,Z) :- abs(X-Y) =< Z.
member(X,[X|_]).
member(X,[_|T]) :- member(X,T).
memberchk(X,L) :- once(member(X,L)).
append([],X,X).
append([H|T],X,[H|R]) :- append(T,X,R).
