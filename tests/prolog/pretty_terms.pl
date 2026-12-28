:- use_module(laws).
:- use_module(library(pprint)).
:- use_module(library(lists)).

render(T,Options,S) :-
    with_output_to(string(S),
        (current_output(Out),print_term(T,[output(Out)|Options]))).
narrow(T,N,S) :- render(T,[right_margin(N),tab_width(0)],S).

law((render(f(A,A,_),[right_margin(M)],S),var(A)),M-S,[72-"f(A,A,_)"]).
law((dif(X,ban),render(f(X,X),[],S),var(X),\+ X=ban,X=ok),S,
    ["f(A,A), % with constraints\n    dif(A,ban)"]).
law((member(N,[7,6]),narrow(f(a,b),N,S)),S,["f(a,b)","f(a,\n  b)"]).
law(render(f(a,b),[right_margin(7),left_margin(1)],S),S,["f(a,\n   b)"]).
law(narrow(foo(verylong,bar(a,b,c),z),11,S),S,
    ["foo(verylong,\n    bar(a,\n        b,\n        c),\n    z)"]).
law(narrow(hello_world(1,2),11,S),S,["hello_world(\n    1,\n    2)"]).
law(narrow([red,green,blue],11,S),S,["[ red,\n  green,\n  blue\n]"]).
law((narrow([abcdef,ghi|X],11,S),var(X)),S,["[ abcdef,\n  ghi\n| _\n]"]).
law(narrow(t{a:red,b:blue},11,S),S,["t{ a: red,\n   b: blue\n }"]).
law(render(foo(alpha,bar(x,y),z),[right_margin(10),tab_width(4)],S),S,
    ["foo(alpha,\n\tbar(x,\n\t\ty),\n\tz)"]).
law(render(foo(a,b),[indent_arguments(2)],S),S,["foo(\n  a,\n  b)"]).
law(render(foo(a,b),[indent_arguments(true)],S),S,["foo(a,\n    b)"]).
law(render(foo(a,b),[indent_arguments(false),right_margin(1)],S),S,["foo(a,b)"]).
law(render(foo(a,b),[right_margin(7),auto_indent_arguments(1)],S),S,["foo(\n a,\n b)"]).
law(render(f('a b'),[write_options([quoted(false)])],S),S,["f(a b)"]).
law(render(a+b,[operators(false)],S),S,["+(a,b)"]).
law(render(a+b,[operators(false),write_options([ignore_ops(false)])],S),S,["a+b"]).
law(render(a+b,[fullstop(true),nl(true)],S),S,["a+b.\n"]).
law(render((foo:-bar(abc),test(z)),[],S),S,["foo :- bar(abc),test(z)"]).
law(narrow(a+(b+c),5,S),S,["a + ( b +\n      c\n    )"]).
law(narrow(f((x,y),(q;r)),7,S),S,["f((x,y),\n  (q;r))"]).
law(narrow((x=(_+b)),72,S),S,["x = _+b"]).
law((member(T,[a-(b-c), f('a b',a+b*c),[a|b],t{a:1,b:[2,3]}]),
     narrow(T,4,S),term_string(U,S),T==U),T,
    [a-(b-c), f('a b',a+b*c),[a|b],t{a:1,b:[2,3]}]).

:- initialization((check_laws(pretty_terms),halt)).
