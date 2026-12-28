:- use_module(laws).
:- use_module(library(unix)).
:- use_module(library(lists)).
:- discontiguous law/3.

law(pipe(taken,_), x, raises(uninstantiation_error(taken))).
law(pipe(_,taken), x, raises(uninstantiation_error(taken))).
law(( catch(pipe(X,X),error(uninstantiation_error(S),_),true),blob(S,stream) ), x, [x]).
law(( pipe(I,O),stream_property(I,input),stream_property(O,output),
      stream_property(I,reposition(false)),stream_property(O,close_on_exec(true)),
      wait_for_input([I],[],0),writeln(O,'λ'),close(O),
      wait_for_input([I],[I],1),read_string(I,_,T),close(I) ), T, ["λ\n"]).
law(( pipe(I,O), close(I),
      catch(setup_call_cleanup(true,(writeln(O,hello),flush_output(O)),close(O,[force(true)])),
            error(io_error(write,C),_),true), C == O ), x,[x]).
law(( pipe(I,O),thread_create((get_char(I,X),thread_send_message(main,got(X))),W,[]),
      put_char(O,a),flush_output(O),thread_get_message(main,got(C),[timeout(2)]),
      thread_join(W,true),close(O),close(I) ), C,[a]).

% A non-terminal interpreter can carry answers over a pair of pipes.
% Explicit prompts for read/1 and terminals with tty(true) still work.
serve(I,O,TTY,Goal) :-
    set_prolog_IO(I,O,O),
    ( TTY == true -> set_stream(I,tty(true)) ; true ),
    call(Goal), close(user_input),close(user_error),close(user_output).
reply(TTY,Goal,Text,Reply) :-
    pipe(R,O), pipe(I,W), thread_create(serve(I,O,TTY,Goal),T,[]),
    format(W,'~s~n',[Text]), close(W),
    read_string(R,_,Reply),close(R),thread_join(T,true).
law(reply(false,prolog,"A=1, B=1.",R),R,["A = B, B = 1.\n\n\n"]).
law(reply(false,prolog,"A=f(A).",R),R,["A = f(A).\n\n\n"]).
law(reply(true,prolog,"A=1.",R),R,["?- A = 1.\n\n?- \n\n"]).
law(reply(false,(prompt1('d> '),read(X),writeln(X)),"a.",R),R,["d> a\n"]).

law(open(pipe(true),append,_), x, raises(existence_error(source_sink,pipe(true)))).
law(open(pipe(true),update,_), x, raises(existence_error(source_sink,pipe(true)))).
law(open(pipe(1),read,_), x, raises(type_error(atom,1))).
law(open(pipe(_),read,_), x, raises(instantiation_error)).
law(( setup_call_cleanup(open(pipe('printf text'),read,S),
                         (stream_property(S,reposition(false)),read_string(S,_,Text)),
                         close(S)) ), Text, ["text"]).
law(( open(pipe("printf abc"),read,S,[alias(pipe_text)]), S == pipe_text,
      read_string(pipe_text,_,Text), close(pipe_text), \+is_stream(pipe_text) ), Text, ["abc"]).
law(( open(pipe('exit 1'),read,S),read_string(S,_,""),close(S) ),x,[x]).
law(( open(pipe('cat > /dev/null'),write,S),writeln(S,hello),close(S) ),x,[x]).
law(( open(pipe('printf abc'),read,S,[type(binary)]),
      get_byte(S,A),get_byte(S,B),get_byte(S,C),get_byte(S,E),close(S) ),
    [A,B,C,E], [[97,98,99,-1]]).

:- initialization((check_laws(pipes),halt),main).
