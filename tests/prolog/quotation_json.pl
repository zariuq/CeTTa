:- use_module(laws).
:- use_module(library(http/json)).

% Placeholders occur only at value positions. The enclosing sentence
% and every occurrence inside a quotation share one variable.
data(X,{|json(X)||{"a": X, "b": [X,{"z": X}], "text": "X"}|}).
late({|json(X,Y)||[X,Y,X]|},Y,X).

law((data(X,D),get_dict(a,D,A),get_dict(b,D,[B,Z]),get_dict(z,Z,C),
     get_dict(text,D,"X"),A==X,B==X,C==X,var(X)),X,[_]).
law((late([A,B,C],Y,X),X==A,Y==B,C==A,X\==Y),ok,[ok]).
law(data("hello",D),D,[#{a:"hello",b:["hello",#{z:"hello"}],text:"X"}]).
law(read_term_from_atom('{|json||{"foo":1,"bar":true,"z":null}|}.',X,[]),X,
    [#{foo:1,bar:true,z:null}]).
law(read_term_from_atom('{|json||[1,"hey",false]|}.',X,[]),X,[[1,"hey",false]]).
law(read_term_from_atom('{|json||[1] [2]|}.',X,[]),X,[[1]]).
law(read_term_from_atom('pair(X,{|json(X)||X|}).',pair(X,X),[variable_names(V)]),
    V,[[('X'=_)]]).
law(read_term_from_atom('x(_X,{|json(_X)||[_X]|}).',T,[]),T,[x(X,[X])]).
law(read_term_from_atom('x(Čas_1,{|json(Čas_1)||[Čas_1]|}).',T,[]),T,[x(X,[X])]).
law(read_term_from_atom('x(X,{|json(X)||[null,1,2,X,4,5]|}).',T,[]),T,[x(X,[null,1,2,X,4,5])]).
law(read_term_from_atom('x(X,{|json||[X,"X"]|}).',_,[]),x,
    raises(syntax_error(json(non_existing_var('X',[]))))).
law(read_term_from_atom('x(X,{|json(p(X))||[X]|}).',_,[]),x,
    raises(syntax_error(json(non_existing_var('X',[]))))).
law(read_term_from_atom('x(Y,X,{|json(X,X,Y)||XYZ|}).',_,[]),x,
    raises(syntax_error(json(non_existing_var('XYZ',['Y'=_,'X'=_]))))).
law(read_term_from_atom('x(X,{|json(X)||{X: 2}|}).',_,[]),x,raises(syntax_error(json(illegal_json)))).
law(read_term_from_atom('x(X,{|json(X)||[X*3]|}).',_,[]),x,raises(syntax_error(json(illegal_array)))).
law(read_term_from_atom('{|json||{"foo":1,"foo":2}|}.',_,[]),x,raises(duplicate_key(foo))).
law(read_term_from_atom('{|json|| |}.',_,[]),x,raises(syntax_error(json(unexpected_end_of_file)))).
law(atom_json_dict('[X]',_,[]),x,raises(syntax_error(json(illegal_json)))).

:- initialization((check_laws(quotation_json),halt)).
