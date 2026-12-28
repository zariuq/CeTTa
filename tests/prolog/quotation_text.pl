:- use_module(laws).
:- use_module(library(quasi_quotations)).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- quasi_quotation_syntax(qq_read).
:- quasi_quotation_syntax(qq_text).
:- quasi_quotation_syntax(qq_name).
:- quasi_quotation_syntax(qq_choose).
:- quasi_quotation_syntax(qq_fail).
:- quasi_quotation_syntax(qq_throw).
:- quasi_quotation_syntax(qq_dcg).
:- quasi_quotation_syntax(qq_stream).
:- quasi_quotation_syntax(qq_bad).
:- quasi_quotation_syntax(qq_open).

qq_read(Content,_,_,T) :- with_quasi_quotation_input(Content,S,read(S,T)).
qq_text(Content,Args,Names,out(Text,Args,Names)) :-
    with_quasi_quotation_input(Content,S,read_string(S,_,Text)).
qq_name(_,[Name],Dict,V) :- memberchk(Name=V,Dict).
qq_choose(_,[Tag],_,X) :-
    ( var(X) -> What=free ; What=bound ),assertz(noticed(Tag-What)),member(X,[a,b]).
qq_fail(_,_,_,_) :- fail.
qq_throw(Content,_,_,_) :- with_quasi_quotation_input(Content,_,throw(broken)).
qq_dcg(Content,_,_,ok) :- phrase_from_quasi_quotation([97,98],Content).
qq_stream(Content,_,_,S) :-
    with_quasi_quotation_input(Content,S,
       ( stream_property(S,encoding(utf8)),stream_property(S,reposition(true)),
         stream_property(S,position(P)),get_code(S,X),set_stream_position(S,P),get_code(S,X) )).
qq_bad(Content,_,_,_) :-
    with_quasi_quotation_input(Content,S,(get_code(S,_),quasi_quotation_syntax_error(malformed))).
qq_open(_,_,_,X) :- dif(X,forbidden).
qq_plain(_,_,_,ignored).
quoted_pair({|qq_name('Y')||unused|},Y,{|qq_read||tree(1,a).|}).
seen(L) :- findall(X,retract(noticed(X)),L).

law(current_prolog_flag(quasi_quotations,Q),Q,[true]).
law(predicate_property(qq_read(_,_,_,_),quasi_quotation_syntax),yes,[yes]).
law(predicate_property(qq_plain(_,_,_,_),quasi_quotation_syntax),yes,[]).
law(quasi_quotation_syntax(not_an_atom(x)),no,raises(type_error(atom,not_an_atom(x)))).
law(quasi_quotation_syntax(_),no,raises(instantiation_error)).
law(quoted_pair(X,Y,Z),q(X,Y,Z),[q(A,A,tree(1,a))]).
law(term_string(T,"{|qq_read||a(b).|}"),T,[a(b)]).
law(term_string(T,"{|qq_text||α.% /* raw */ || ' \n世界|}"),T,
    [out("α.% /* raw */ || ' \n世界",[],[])]).
law(term_to_atom(T,'{|qq_text|||}'),T,[out("",[],[])]).
law(atom_to_term('f({|qq_text(X)||ok|},X,Y)',T,N),T-N,
    [f(out("ok",[A],['X'=A,'Y'=B]),A,B)-['X'=A,'Y'=B]]).
law((open_string("f({|qq_read||z.|}). next.",S),
     call_cleanup((read(S,T),read_term(S,N,[])),close(S))),T-N,[f(z)-next]).
law((open_string("{|qq_text||α|}.",S),call_cleanup(read_term(S,V,[]),close(S))),V,
    [out("α",[],[])]).
law((term_string(S,"{|qq_stream||a|}"),\+is_stream(S)),ok,[ok]).
law(term_string(T,"{|qq_dcg||ab|}"),T,[ok]).
law(term_string(_,"{|qq_dcg||abc|}"),no,raises(syntax_error(quasi_quotation_parser_failed))).
law(term_string(_,"{|qq_read||a b.|}"),no,raises(syntax_error(operator_expected))).
law(term_string(_,"{|qq_fail||v|}"),no,raises(syntax_error(quasi_quote_parser_failed))).
law(term_string(_,"{|qq_throw||v|}"),no,throws(broken)).
law(term_string(_,"{|qq_bad||v|}"),no,raises(syntax_error(malformed))).
law((term_string(T,"{|qq_open||x|}"),garbage_collect,\+T=forbidden,T=ok),T,[ok]).
law(term_string(_,"{|qq_plain||z|}"),no,raises(syntax_error(unknown_quasi_quotation_syntax(qq_plain,user)))).
law(read_term_from_atom("{|absent||z|}",_,[syntax_errors(quiet)]),no,[]).
law(term_string(_,"{|42||raw|}",[quasi_quotations(_)]),no,raises(syntax_error(invalid_quasi_quotation_syntax(42)))).
law(term_string(_,"{|qq_read|bad|}"),no,raises(syntax_error(double_bar_expected))).
law(term_string(_,"{|qq_text||no end"),no,raises(syntax_error(end_of_file_in_quasi_quotation))).
law((seen(_),term_string(T,"f({|qq_choose(1)||x|},{|qq_choose(2)||y|})"),seen(L)),T-L,
    [f(a,a)-[1-free,2-free]]).
law((seen(_),term_string(b,"{|qq_choose(3)||x|}"),seen(L)),L,[[3-bound]]).
law((seen(_),\+term_string(f(a),"g({|qq_choose(4)||x|})"),seen(L)),L,[[]]).
law((seen(_),term_string(T,"{|qq_choose(5)||a|}",[quasi_quotations(Q)]),seen(L)),
    out(T,Q,L),[out(A,[quasi_quotation(qq_choose(5),[97],[],A)],[])]).
law(read_term_from_atom("p(X,{|foo(X)||α β|},Y)",T,
     [variable_names(N),subterm_positions(P),quasi_quotations(Q),variables(V)]),
    out(T,N,P,Q,V),[out(p(A,R,B),['X'=A,'Y'=B],
        term_position(0,22,0,1,[2-3,quasi_quotation_position(4,19,foo(A),
         term_position(6,12,6,9,[10-11]),14-17),20-21]),
        [quasi_quotation(foo(A),[945,32,946],['X'=A,'Y'=B],R)],[A,B])]).
law(term_string(T,"f({|a||x|},{|b(Y)||y|},_)",[quasi_quotations(Q),variables(V),singletons(L)]),
    out(T,Q,V,L),[out(f(A,B,C),[quasi_quotation(a,[120],['Y'=Y],A),
        quasi_quotation(b(Y),[121],['Y'=Y],B)],[Y,C],['Y'=Y,'_'=C])]).
law(setup_call_cleanup(set_prolog_flag(quasi_quotations,false),
     term_string(_,"{|qq_read||z.|}"),set_prolog_flag(quasi_quotations,true)),no,
     raises(syntax_error(quoted_punctuation))).

:- initialization((check_laws(quotation_text),halt)).
