% Maximal spans are local until observed. A conversion can consume the span
% directly. Unsupported inputs or an action outside the admitted path must
% resume the original program without publishing any part of the read.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- discontiguous law/3.

chunk(Cs) --> string_without(" ;()", Cs), { Cs \= [] }.
as_name(A) --> chunk(Cs), {atom_codes(A,Cs)}.
as_text(T) --> chunk(Cs), {string_codes(T,Cs)}.
possibly_empty(A) --> string_without(",", Cs), {atom_codes(A,Cs)}.
stop_at_lambda(A) --> string_without("λ", Cs), {atom_codes(A,Cs)}.
renamed(A) --> chunk(Cs),
    { string_codes("!",[Special]),
      ( Cs = [Special|_] -> assertz(noticed(Cs)), A=special
      ; atom_codes(R,Cs), ( R=first -> A=before ; R=second -> A=after ; A=R ) ) }.
same_key(A) --> chunk(Cs),
    {atom_codes(R,Cs),( R=one -> A=first ; R=one -> A=second ; A=R )}.

law(phrase(chunk(Cs),[97,98,99,32,1],Rest),Cs-Rest,[[97,98,99]-[32,1]]).
law(phrase(chunk(_),[32,97],_),yes,[]).
law(phrase(chunk(_),[],_),yes,[]).
law(phrase(chunk(_),[59,955],_),yes,[]).
law(phrase(as_name(A),[97,98,97],R),A-R,[aba-[]]).
law(phrase(as_text(A),[48,49,59,50],R),A-R,["01"-[59,50]]).
law(phrase(as_name(A),[49,95,50,95,51,41],R),A-R,['1_2_3'-[41]]).
law(phrase(possibly_empty(A),[44,97],R),A-R,[''-[44,97]]).
law(phrase(possibly_empty(A),[],R),A-R,[''-[]]).
law(phrase(stop_at_lambda(A),[97,955,98],R),A-R,[a-[955,98]]).
law(phrase(stop_at_lambda(A),[97,98],R),A-R,[ab-[]]).
law(phrase(stop_at_lambda(A),[954,956,955,97],R),A-R,['κμ'-[955,97]]).
law(phrase(as_text(A),[955,8704,128075,32],R),A-R,["λ∀👋"-[32]]).
law(phrase(as_text(A),[128075,955,59,90],R),A-R,["👋λ"-[59,90]]).
law((phrase(as_name(A),[55295,57344,1114111,32],R),atom_codes(A,Cs)),Cs-R,
    [[55295,57344,1114111]-[32]]).
law(phrase(as_name(_),[97,55296,32],_),no,raises(type_error(character_code,55296))).
law(phrase(as_name(_),[97,57343,32],_),no,raises(type_error(character_code,57343))).
law(phrase(as_text(_),[1114112,32],_),no,raises(type_error(character_code,1114112))).
law((member(N,[127,128,129]),findall(128075,between(1,N,_),Cs,[32]),
     phrase(as_name(A),Cs,[32]),atom_length(A,N)),N,[127,128,129]).
law(phrase(as_name(A),[955,98,40],R),A-R,['λb'-[40]]).
law((phrase(as_name(A),[97,0,98,40],R),atom_codes(A,Cs)),Cs-R,[[97,0,98]-[40]]).
law((phrase(as_text(A),[97,0,98,40],R),string_codes(A,Cs)),Cs-R,[[97,0,98]-[40]]).
law(phrase(renamed(A),[102,105,114,115,116,32],R),A-R,[before-[32]]).
law(phrase(renamed(A),[115,101,99,111,110,100],R),A-R,[after-[]]).
law(phrase(renamed(A),[110,111,110,101],R),A-R,[none-[]]).
law(phrase(same_key(A),[111,110,101],R),A-R,[first-[]]).
law((phrase(renamed(A),[33,97,32],R),findall(X,retract(noticed(X)),L)),A-R-L,
    [special-[32]-[[33,97]]]).
law((L=[97,98,32,120], L=[_,_|T], phrase(as_name(A),L,R), same_term(R,T)),A,[ab]).
law((call_cleanup(phrase(as_name(A),[97,32],R),Done=true),Done==true),A-R,[a-[32]]).
law((call_cleanup(phrase(chunk(A),[97,32],R),Done=true),Done==true),A-R,[[97]-[32]]).
law((freeze(A,assertz(noticed(A))),phrase(as_name(A),[97,32],R),
     findall(Y,retract(noticed(Y)),Seen)),R-Seen,[[32]-[a]]).
law((phrase(as_name(A),[97,98,32|T],R),T=[99]),A-R,[ab-[32,99]]).
law(phrase(as_name(a),[97,98,32],_),yes,[]).
law(phrase(chunk(R),[97,32],R),yes,[]).
law(phrase(chunk([97]),[97,98,32],R),R,[[98,32]]).
law((member(N,[127,128,129,513]),findall(97,between(1,N,_),Cs,[32]),
     phrase(as_name(A),Cs,[32]),atom_length(A,N)),N,[127,128,129,513]).

% The exact meanings of the called predicates count, including after
% replacement. Keep unequal output positions, repeated fields and all
% actions that can happen before a test fails.
touch(A) --> chunk(Cs), {assertz(noticed(Cs)),atom_codes(A,Cs)}.
alternative(A) --> chunk(Cs), {atom_codes(A,Cs)}.
alternative(other) --> [].
same_tail(A,S,T) :- chunk(A,S,T), A=T.
wrong_branch(A) --> chunk(Cs), { (Cs=[97|_] -> throw(seen) ; atom_codes(A,Cs)) }.
law((phrase(touch(A),[97,98],R),findall(X,retract(noticed(X)),L)),A-R-L,[ab-[]-[[97,98]]]).
law(phrase(alternative(A),[97],R),A-R,[a-[],other-[97]]).
law(same_tail(_,[97,32],_),no,[]).
law(phrase(wrong_branch(_),[97],_),no,throws(seen)).
law(phrase(wrong_branch(A),[98],R),A-R,[b-[]]).
part(Cs) --> string_without(" ", Cs).
via_part(A) --> part(Cs), {atom_codes(A,Cs)}.
law((phrase(via_part(A),[98],R), abolish(part/3), assertz(part([99],X,X)),
     phrase(via_part(B),[98],S)), A-R-B-S, [b-[]-c-[98]]).

% Leading and trailing scanners can compose with a word. The caller
% supplies the other arguments, including a carried environment.
trimmed(A,S,S) --> blanks, as_name(A), blanks.
spaced(A,S,S) --> blanks, [35], !, {A=marker}.
spaced(A,S,S) --> blanks, as_name(A), blanks.
spaced_rename(A) --> blanks, renamed(A), blanks.
spaced_input(S,A,S) --> blanks, as_text(A).
trailing(A) --> as_name(A), blanks.
repeat_pass(A,S,S,S) --> blanks, as_name(A), blanks.
early_choice(A) --> blanks, [97], {A=first}.
early_choice(A) --> blanks, as_name(A), blanks.
recorded(A) --> blanks, {assertz(noticed(start))}, as_name(A), blanks.
alias_result(S,S) --> blanks, as_name(S), blanks.

law(phrase(trimmed(A,a,S),[32,32,97,32,32,59],R),A-S-R,[a-a-[59]]).
law(phrase(trimmed(_,value,_),[32,32,41],_),no,[]).
law(phrase(trimmed(A,a,S),[32,955,32,59],R),A-S-R,['λ'-a-[59]]).
law(phrase(spaced(A,a,S),[32,35,97],R),A-S-R,[marker-a-[97]]).
law(phrase(spaced(A,b,S),[32,98,99,32,59],R),A-S-R,[bc-b-[59]]).
law(phrase(spaced(A,b,S),[32,955,99,32,59],R),A-S-R,['λc'-b-[59]]).
law(phrase(spaced(A,b,S),[32,98,99,32,955],R),A-S-R,[bc-b-[955]]).
law(phrase(spaced_input(one,A,K),[32,97,32,102],R),A-K-R,["a"-one-[32,102]]).
law(phrase(trailing(A),[97,32,32,59],R),A-R,[a-[59]]).
law(phrase(repeat_pass(A,yes,X,Y),[32,97,32,32,59],R),A-X-Y-R,[a-yes-yes-[59]]).
law((phrase(spaced(A,box(X),K),[32,97,32,32,59],R),K=box(V),X==V,X=set),A-K-R,[a-box(set)-[59]]).
law((S=box(abc),phrase(spaced(A,S,K),[32,97,59],R),same_term(S,K)),A-R,[a-[59]]).
law((call_cleanup(phrase(spaced(A,x,K),[32,97,59],R),Done=true),Done==true),A-K-R,[a-x-[59]]).
law(phrase(early_choice(A),[32,97,98,59],R),A-R,[first-[98,59],ab-[59]]).
law((phrase(recorded(A),[32,97,32,59],R),findall(X,retract(noticed(X)),L)),A-R-L,[a-[59]-[start]]).
law((phrase(spaced_rename(A),[32,33,97,32,59],R),findall(X,retract(noticed(X)),L)),
    A-R-L,[special-[59]-[[33,97]]]).
law(phrase(alias_result(x,y),[32,97,32,59],_),no,[]).
law(phrase(spaced(X,x,X),[32,97,59],_),no,[]).
law((L=[32,97,32,59,80],L=[_,_,_|Tail],phrase(spaced(A,s,T),L,R),same_term(R,Tail)),A-T,[a-s]).

:- initialization((check_laws(grammar_words),halt)).
