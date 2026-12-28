:- use_module(laws).
:- use_module(library(strings)).

greeting(X,S) :- S={|string(X)||Hello {X}!|}.
unnamed(X,S) :- S={|string(X)||Value {Other,no}.|}.
missing(X,S) :- S={|string(X)||{Who}|}.
head(X,{|string(X)||{X} and {X}|}).
hello(X,S) :- S={|string(X)||
   |Here is
   |  {X}!
   |}.
literal(X,S) :- S={|string(X)||{@write(ok)}|}.
nested(X,S) :- S=box({|string(X)||{X}|},{|string||{X}|}).
empty(X,S) :- S={|string(X)|||}.

law(greeting(you,S),S,["Hello you!"]).
law(greeting(2+2,S),S,["Hello 2+2!"]).
law(unnamed(you,S),S,["Value no."]).
law(missing(you,_),x,raises(existence_error(template_var,'Who'))).
law(head(yes,S),S,["yes and yes"]).
law(hello(world,S),S,["Here is\n  world!\n"]).
law(literal(arg,S),S,["{@write(ok)}"]).
law(nested(9,S),S,[box("9","{X}")]).
law(empty(any,S),S,[""]).
law(read_term_from_atom('{|string||abc |}.',S,[]),S,["abc "]).
law(read_term_from_atom('{|string||\n  |abc \n  | def\n  |}.',S,[]),S,["abc \n def\n"]).
law(read_term_from_atom('{|string||\n\n  foo\n|}.',S,[]),S,["\nfoo\n"]).
law(read_term_from_atom('{|string||\n|}.',S,[]),S,[""]).
law(read_term_from_atom('{|string|||}.',S,[]),S,[""]).
law(read_term_from_atom('{|string||abc {X}|}.',S,[]),S,["abc {X}"]).
law((read_term_from_atom('x(X,Y,{|string(Y,X)||{X}{X}{Y,no}|}).',x(X,Y,Term),[]),
     compound_name_arguments(Term,'.',[strings{type:string},exec(Parts,Map)]),
     Map==['X'=X,'Y'=Y],X\==Y),
    Parts,[["",var('X'),"",var('X'),"",var('Y',"no")]]).
law(interpolate_string("hi {X,there}",S,[],[]),S,["hi there"]).
law(interpolate_string("hi {X,there}",S,['X'=you],[]),S,["hi you"]).
law(interpolate_string("hi {@write(ok)}",S,[],[goals(true)]),S,["hi ok"]).
law(interpolate_string("",S,[],[]),S,[""]).

:- initialization((check_laws(quotation_strings),halt)).
