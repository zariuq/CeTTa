:- module(brace_operators,[law/3]).
:- use_module(laws).
:- discontiguous law/3.

% The dictionary tag touches its brace. A postfix block must stay
% separate, even when the operand is a variable or a quoted atom.
read_op(Spec,Source,T,Pos) :-
    setup_call_cleanup(op(200,Spec,{}),
        read_term_from_atom(Source,T,[module(brace_operators),subterm_positions(Pos)]),
        op(0,Spec,{})).
round_trip(Spec,Source,Text) :-
    setup_call_cleanup(op(200,Spec,{}),
        ( read_term_from_atom(Source,T,[module(brace_operators)]),
          with_output_to(atom(Text),write_term(T,[quoted(true),module(brace_operators)])),
          read_term_from_atom(Text,U,[module(brace_operators)]), T =@= U ),
        op(0,Spec,{})).

law(brace_operators:read_op(yf,'f {x}',T,P),T-P,
    [{}({x},f)-term_position(0,5,0,0,[brace_term_position(2,5,3-4),0-1])]).
law(brace_operators:read_op(yf,'f {}',T,P),T-P,[{f}-term_position(0,4,2,4,[0-1])]).
law(brace_operators:read_op(yf,'f{x:1}',T,_),T,[f{x:1}]).
law(brace_operators:read_op(yf,'f{x}',_,_),no,raises(syntax_error(colon_expected))).
law(brace_operators:read_op(yf,'f {x} {y}',T,_),T,[{}({y},{}({x},f))]).
law(brace_operators:read_op(yf,'f {x}+g',T,_),T,[{}({x},f)+g]).
law(brace_operators:read_op(yf,'F {x}',T,_),T,[{}({x},_)]).
law(brace_operators:read_op(yf,'f {a,b}',T,_),T,[{}({a,b},f)]).
law(brace_operators:read_op(yf,'f {x} g',_,_),no,raises(syntax_error(operator_expected))).
law(brace_operators:read_op(fy,'{x} a',T,P),T-P,
    [{}({x},a)-term_position(0,5,0,0,[brace_term_position(0,3,1-2),4-5])]).
law(brace_operators:read_op(xfx,'f {x} b',T,P),T-P,
    [{}({x},f,b)-term_position(0,7,0,0,[brace_term_position(2,5,3-4),0-1,6-7])]).
law(brace_operators:read_op(xfx,'f {x}',_,_),no,raises(syntax_error(operator_balance))).
law(brace_operators:round_trip(yf,'f {x}',Text),Text,['f {x}']).
law(brace_operators:round_trip(yf,'f {x}{y}',Text),Text,['f {x}{y}']).
law(brace_operators:round_trip(yf,'(a+b) {x}',Text),Text,['(a+b){x}']).
law(brace_operators:round_trip(fy,'{x} f',Text),Text,['{x}f']).
law(brace_operators:round_trip(xfx,'f {x} b',Text),Text,['f {x}b']).
law(read_term_from_atom('f {x}',_,[module(brace_operators)]),no,raises(syntax_error(operator_expected))).

named(local,_) :- write(here).
user:named(local,_) :- write(there).
render(local,T) :- with_output_to(atom(T),write_term(local,[portray_goal(named)])).
render(qualified,T) :- with_output_to(atom(T),write_term(local,[portray_goal(user:named)])).
render(syntax,T) :- with_output_to(atom(T),write_term(local,[module(user),portray_goal(named)])).
render(stream,T) :- with_output_to(atom(T),(current_output(S),write_term(S,local,[portray_goal(named)]))).
law(brace_operators:render(local,T),T,[here]).
law(brace_operators:render(qualified,T),T,[there]).
law(brace_operators:render(syntax,T),T,[here]).
law(brace_operators:render(stream,T),T,[here]).

:- initialization((check_laws(brace_operators),halt)).
