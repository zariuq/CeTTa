/* Read a format into text and escapes while collecting its argument
 * types. Reading a format never calls its formatting predicates. */
:- module(prolog_format,[format_spec/2,format_spec//1,format_types/2]).
:- autoload(library(error),[existence_error/2,instantiation_error/1]).

format_spec(Format,Spec) :- codes(Format,Codes),format_spec(Spec,Codes,[]).
format_spec(Spec,Codes,Rest) :- spec(standard,Spec,Codes,Rest).
format_types(Format,Types) :- format_spec(Format,Spec),types(standard,Spec,Types,[]).

% The elements of a list are looked at when their part is read.
codes(Format,Codes) :- ( is_list(Format) -> Codes=Format ; string_codes(Format,Codes) ).

% The program checker also knows the runtime's extended directives.
argument_count(Codes,Count) :-
    ( spec(check,Spec,Codes,[]) -> types(check,Spec,Args,[]),length(Args,Count)
    ; throw(format_error(format('truncated format specification'))) ).

% A specification that is known to end leaves the other codes. What begins with a tilde has to be
% an escape.
spec(_,[Part|_],Codes,_) :- var(Codes), !, var(Part), instantiation_error(Codes).
spec(Mode,[Part|Spec],[C|Cs],Rest) :- !, part(Mode,Part,[C|Cs],Later),spec(Mode,Spec,Later,Rest).
spec(_,[],Rest,Rest).

part(Mode,escape(Argument,Colon,Action),[126|Codes],Rest) :- !,
    parameter(Codes,After,Argument),
    ( After=[58|Tail] -> Colon=colon ; Colon=no_colon,Tail=After ),
    Tail=[Code|Rest], char_code(Action,Code),
    ( action(Action,_) -> true ; extension(Mode,Action,_) ).
part(_,text(Text),[C|Cs],Rest) :- literal(Cs,Rest,Tail),string_codes(Text,[C|Tail]).

literal(Cs,_,_) :- var(Cs), !, instantiation_error(Cs).
literal([C|Cs],Rest,Text) :- C \== 126, !, Text=[C|Tail],literal(Cs,Rest,Tail).
literal(Rest,Rest,[]).

types(_,[]) --> [].
types(Mode,[Part|Spec]) --> part_types(Part,Mode),types(Mode,Spec).
part_types(text(_),_) --> [].
part_types(escape(Argument,_,Action),Mode) -->
    ( { Argument==star } -> [number] ; [] ),
    { action(Action,Types) -> true ; extension(Mode,Action,Types) },
    Types.

parameter([42|Rest],Rest,star) :- !.
parameter([96|Cs],Rest,character(C)) :- !, Cs=[C|Rest].
parameter(Codes,Rest,number(N)) :-
    ( Codes=[45,D|Ds] -> Sign = -1
    ; Codes=[43,D|Ds] -> Sign = 1
    ; Codes=[D|Ds], Sign = 1 ),
    digit(D), !, Start is D-48,digits(Ds,Rest,Start,Value),N is Sign*Value.
parameter(Rest,Rest,nothing).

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
