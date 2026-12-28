/* Read a format into text and escapes while collecting its argument
 * types. Reading a format never calls its formatting predicates. */
:- module(prolog_format,[format_spec/2,format_spec//1,format_types/2]).
:- autoload(library(lists),[append/3]).
:- autoload(library(error),[existence_error/2]).

format_spec(Format,Spec) :-
    string_codes(Format,Codes), format_spec(Spec,Codes,[]).
format_spec(Spec,Codes,Rest) :-
    parts(standard,Codes,Items,_,[]), Rest=[], Spec=Items.
format_types(Format,Types) :-
    string_codes(Format,Codes), parts(standard,Codes,_,Args,[]), Types=Args.

% The program checker also knows the runtime's extended directives.
argument_count(Codes,Count) :-
    ( parts(check,Codes,_,Args,[]) -> length(Args,Count)
    ; throw(format_error(format('truncated format specification'))) ).

parts(_,[],[],End,End).
parts(Mode,[126|Codes],[escape(N,Colon,Action)|Items],Types,End) :- !,
    parameter(Codes,After,N,Types,More),
    ( After=[58|Tail] -> Colon=colon ; Colon=no_colon,Tail=After ),
    Tail=[Code|Rest], char_code(Action,Code),
    ( action(Action,Args) -> true ; extension(Mode,Action,Args) ),
    append(Args,Next,More),parts(Mode,Rest,Items,Next,End).
parts(Mode,[C|Cs],[text(Text)|Items],Types,End) :-
    literal(Cs,Rest,Tail),string_codes(Text,[C|Tail]),parts(Mode,Rest,Items,Types,End).

literal([],[],[]).
literal([126|Cs],[126|Cs],[]) :- !.
literal([C|Cs],Rest,[C|Text]) :- literal(Cs,Rest,Text).

parameter([42|Rest],Rest,star,[number|Ts],Ts) :- !.
parameter([96|Cs],Rest,character(C),Ts,Ts) :- !, Cs=[C|Rest].
parameter(Codes,Rest,number(N),Ts,Ts) :-
    ( Codes=[45,D|Ds] -> Sign = -1
    ; Codes=[43,D|Ds] -> Sign = 1
    ; Codes=[D|Ds], Sign = 1 ),
    digit(D), !, Start is D-48,digits(Ds,Rest,Start,Value),N is Sign*Value.
parameter(Rest,Rest,nothing,Ts,Ts).

digit(D) :- D>=48,D=<57.
digits([D|Ds],Rest,A,N) :- digit(D), !, B is A*10+D-48,digits(Ds,Rest,B,N).
digits(Rest,Rest,N,N).

action(a,[atom]).
action(c,[integer]).
action(d,[integer]).
action('D',[integer]).
action('I',[integer]).
action(r,[integer]).
action('R',[integer]).
action(f,[float]).
action(e,[float]).
action('E',[float]).
action(g,[float]).
action('G',[float]).
action(i,[any]).
action(k,[any]).
action(p,[any]).
action(q,[any]).
action(w,[any]).
action('W',[any,list]).
action(s,[text]).
action(@,[callable]).
action(~,[]).
action(t,[]).
action(n,[]).
action('N',[]).
action('|',[]).
action(+,[]).

extension(standard,Action,_) :- existence_error(format_character,Action).
extension(check,Action,Args) :-
    ( (Action==h ; Action=='H' ; Action=='F') -> Args=[float]
    ; current_format_predicate(Action,M:Head),atom(M)
    -> compound_name_arity(Head,_,Arity), N is Arity-1, length(Args,N)
    ; throw(format_error(existence_error(format_character,Action))) ).
