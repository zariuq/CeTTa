% ISO helpers for the external Logtalk Prolog tests. Each case has a
% fresh process and directory. A skipped precondition and a mismatch
% have distinct exit statuses.
lt_case(Require,Setup,Goal,Expected,Cleanup) :-
    lt_run(Require,Setup,Goal,Expected,Cleanup,Result),
    ( Result==skipped -> halt(3)
    ; Result==ok -> halt
    ; lt_bad(Result) ).

lt_run(Require,Setup,Goal,Expected,Cleanup,Result) :-
    ( catch(once(Require),Error,lt_requirement(Error)) ->
        lt_execute(Setup,Goal,Expected,Cleanup,Result)
    ; Result=skipped ).

% Two optional features used as preconditions. Such a guard failing
% skips the test. The same exception in a goal is an observed outcome.
lt_requirement(error(existence_error(procedure,predicate_property/2),_)) :- !,fail.
lt_requirement(error(domain_error(prolog_flag,encoding),_)) :- !,fail.
lt_requirement(Error) :- throw(Error).

lt_execute(Setup,Goal,Expected,Cleanup,Result) :-
    ( once(Setup) -> true ; lt_bad(setup(Setup)) ),
    catch((lt_proof(Expected,Goal) -> Outcome=success ; Outcome=failure),
          Ball, Outcome=throw(Ball)),
    ( lt_agrees(Expected,Outcome) -> Result=ok ; Result=wrong(Expected,Outcome) ),
    ( once(Cleanup) -> true ; lt_bad(cleanup(Cleanup)) ).

lt_bad(T) :- write_canonical(user_error,T), nl(user_error), halt(4).
lt_unavailable(Feature) :- write_canonical(user_error,Feature), nl(user_error), halt(5).

% Leave the goal's choices exactly as they are at the first answer.
% Neither a failing check nor cleanup may retry the tested goal.
lt_probe(Require,Setup,Goal,Expected,Cleanup) :-
    ( catch(once(Require),Error,lt_requirement(Error)) -> true ; halt(3) ),
    ( once(Setup) -> true ; lt_bad(setup(Setup)) ),
    call(Goal),
    ( lt_post(Expected) -> true ; lt_bad(postcondition(Expected)) ),
    ( once(Cleanup) -> true ; lt_bad(cleanup(Cleanup)) ).
lt_post(deterministic).
lt_post(deterministic(Test)) :- call(Test).

lt_proof(exists(Test),G) :- !, call(G),call(Test).
lt_proof(all(Test),G) :- !, lt_forall(G,Test).
lt_proof(deterministic,G) :- !, findall(ok,G,[ok]).
lt_proof(deterministic(Test),G) :- !, findall(Test,G,[Post]),call(Post).
lt_proof(property(G),_) :- !, lt_property(G).
lt_proof(_,G) :- call(G).

lt_agrees(true,success).
lt_agrees(true(Test),success) :- call(Test).
lt_agrees(false,failure).
lt_agrees(fail,failure).
lt_agrees(variant(A,B),success) :- lt_variant(A,B).
lt_agrees(subsumes(E,A),success) :- subsumes_term(E,A).
lt_agrees(exists(_),success).
lt_agrees(all(_),success).
lt_agrees(deterministic,success).
lt_agrees(deterministic(_),success).
lt_agrees(property(_),success).
lt_agrees(error(E),throw(error(A,_))) :- subsumes_term(E,A).
lt_agrees(errors(Es),throw(error(A,_))) :- lt_member(E,Es),subsumes_term(E,A).
lt_agrees(ball(E),throw(A)) :- subsumes_term(E,A).
lt_agrees(balls(Es),throw(A)) :- lt_member(E,Es),subsumes_term(E,A).

lt_variant(A,B) :- copy_term(B,Fresh),subsumes_term(A,Fresh),subsumes_term(Fresh,A).
lt_assert(G) :- (call(G) -> true ; throw(assertion_failed(G))).
lt_member(X,[X|_]).
lt_member(X,[_|T]) :- lt_member(X,T).
lt_forall(G,P) :- \+ (call(G), \+call(P)).
lt_between(A,B,A) :- A=<B.
lt_between(A,B,C) :- A<B,N is A+1,lt_between(N,B,C).
lt_tag([],[]).
lt_tag([H|T],[H-H|Pairs]) :- lt_tag(T,Pairs).
lt_untag([],[]).
lt_untag([H-_|Pairs],[H|T]) :- lt_untag(Pairs,T).
lt_msort(X,Y) :- lt_tag(X,Tagged),keysort(Tagged,Sorted),lt_untag(Sorted,Y).

% The lgtunit approximate comparison uses an absolute tolerance
% near zero and a relative one away from it.
lt_close([],[]) :- !.
lt_close([X|Xs],[Y|Ys]) :- !,lt_close(X,Y),lt_close(Xs,Ys).
lt_close(X,Y) :-
    Diff is abs(X-Y),
    ( Diff < 2.220446049250313e-14 -> true
    ; Diff < 1.0e-5 * max(abs(X),abs(Y)) ).

% Exercise the supplied unary properties on a reproducible population.
lt_property(T) :-
    ( T=..[F,+Type],once(lt_sample(Type,_)) -> lt_forall(lt_sample(Type,X),call(F,X))
    ; lt_unavailable(property(T)) ).
lt_sample(integer,I) :- lt_between(-50,49,I).
lt_sample(float,F) :- lt_between(-50,49,I),F is (I+0.125)/3.0.
lt_sample(term,X) :- lt_between(0,99,I),lt_shape(I,X).
lt_shape(0,X) :- !,X=X.
lt_shape(N,T) :-
    I is N mod 5,J is N//5,
    ( I=:=0 -> T=x
    ; I=:=1 -> T=N
    ; I=:=2 -> T=f(Y,Y)
    ; I=:=3 -> T=[_,N|_]
    ; lt_shape(J,U),T=g(U,_,U) ).

lt_put_codes([],_,_).
lt_put_codes([C|Cs],S,Kind) :-
    ( Kind==text -> put_code(S,C) ; put_byte(S,C) ),lt_put_codes(Cs,S,Kind).
lt_get_codes(S,Kind,Codes) :-
    ( Kind==text -> get_code(S,C) ; get_byte(S,C) ),
    ( C=:= -1 -> Codes=[] ; Codes=[C|Cs],lt_get_codes(S,Kind,Cs) ).
lt_codes(A,L) :- lt_text(A,L,[]).
lt_text([],T,T) :- !.
lt_text([H|R],L,T) :- !,lt_text(H,L,M),lt_text(R,M,T).
lt_text(I,[I|T],T) :- integer(I),!.
lt_text(A,L,T) :- atom_codes(A,Cs),lt_prepend(Cs,T,L).
lt_prepend([],T,T).
lt_prepend([H|R],T,[H|L]) :- lt_prepend(R,T,L).

lt_file_path(Name,Name).
lt_create_text_file(File,Text) :- lt_codes(Text,Codes),lt_make_file(File,text,Codes).
lt_create_binary_file(File,Bytes) :- lt_make_file(File,binary,Bytes).
lt_make_file(File,Kind,Codes) :-
    open(File,write,S,[type(Kind)]),lt_put_codes(Codes,S,Kind),close(S).
lt_ensure_file(File) :- open(File,append,S),close(S).
lt_closed_input_stream(S,Opts) :-
    lt_ensure_file(lt_closed_input),open(lt_closed_input,read,S,Opts),close(S).
lt_closed_output_stream(S,Opts) :- open(lt_closed_output,write,S,Opts),close(S).
lt_stream_position(P) :-
    lt_ensure_file(lt_position),open(lt_position,read,S,[reposition(true)]),
    stream_property(S,position(P)),close(S).

lt_reset(Name) :-
    ( stream_property(Stream,alias(Name)) -> close(Stream) ; true ).
% The ISO text streams already use UTF-8. This translation applies
% only to harness files. Options on a tested open/4 are left intact.
lt_io([encoding('UTF-8')],[]) :- !.
lt_io(Opts,Opts).
lt_input(Name,Kind,Codes,Opts) :-
    lt_reset(Name),
    atom_concat(lt_input_,Name,File),lt_make_file(File,Kind,Codes),
    lt_io(Opts,Options),open(File,read,S,[alias(Name),type(Kind)|Options]),
    ( Name==lt_input -> set_input(S) ; true ).
lt_set_text_input(X) :- lt_set_text_input(lt_input,X,[]).
lt_set_text_input(A,X) :- lt_set_text_input(A,X,[]).
lt_set_text_input(A,X,Opts) :- lt_codes(X,L),lt_input(A,text,L,Opts).
lt_set_binary_input(X) :- lt_input(lt_input,binary,X,[]).
lt_set_binary_input(A,X) :- lt_input(A,binary,X,[]).
lt_set_binary_input(A,X,Opts) :- lt_input(A,binary,X,Opts).
lt_check_text_input(X) :- lt_check_text_input(lt_input,X).
lt_check_text_input(A,X) :- lt_codes(X,L),lt_get_codes(A,text,L).
lt_check_binary_input(X) :- lt_check_binary_input(lt_input,X).
lt_check_binary_input(A,X) :- lt_get_codes(A,binary,X).
lt_text_input_assertion(X,Test) :- lt_text_input_assertion(lt_input,X,Test).
lt_text_input_assertion(A,X,L==E) :- lt_get_codes(A,text,L),lt_codes(X,E).

lt_output(Name,Kind,Codes,Opts) :-
    lt_reset(Name),
    atom_concat(lt_output_,Name,File),
    lt_io(Opts,Options),
    open(File,write,S,[alias(Name),type(Kind)|Options]),lt_put_codes(Codes,S,Kind),
    ( Name==lt_output -> set_output(S) ; true ).
lt_set_text_output(X) :- lt_set_text_output(lt_output,X,[]).
lt_set_text_output(A,X) :- lt_set_text_output(A,X,[]).
lt_set_text_output(A,X,Opts) :- lt_codes(X,L),lt_output(A,text,L,Opts).
lt_set_binary_output(X) :- lt_output(lt_output,binary,X,[]).
lt_set_binary_output(A,X) :- lt_output(A,binary,X,[]).
lt_set_binary_output(A,X,Opts) :- lt_output(A,binary,X,Opts).
lt_suppress_text_output :- lt_set_text_output('').
lt_read_back(A,Kind,Words) :-
    atom_concat(lt_output_,A,File),close(A),lt_contents(File,Kind,Words).
lt_contents(File,Kind,Codes) :-
    open(File,read,S,[type(Kind)]),lt_get_codes(S,Kind,Codes),close(S).
lt_check_text_file(File,Text) :- lt_codes(Text,E),lt_contents(File,text,E).
lt_check_text_output(A,Text) :- lt_codes(Text,E),lt_read_back(A,text,E).
lt_check_text_output(Text) :- lt_check_text_output(lt_output,Text).
lt_text_output_assertion(X,Test) :- lt_text_output_assertion(lt_output,X,Test).
lt_text_output_assertion(A,X,L==E) :- lt_codes(X,E),lt_read_back(A,text,L).
lt_text_output_assertion(A,X,Opts,Test) :- lt_io(Opts,[]),lt_text_output_assertion(A,X,Test).
lt_binary_output_assertion(X,Test) :- lt_binary_output_assertion(lt_output,X,Test).
lt_binary_output_assertion(A,E,L==E) :- lt_read_back(A,binary,L).
lt_text_output_contents(X) :- lt_text_output_contents(lt_output,X).
lt_text_output_contents(A,X) :- lt_read_back(A,text,L),atom_codes(T,L),atom_chars(T,X).
