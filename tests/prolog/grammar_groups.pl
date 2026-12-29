% Ordered grammar search over bracketed sequences with a final word.
% The earlier arms, empty lists and actions remain ordinary clauses.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- discontiguous law/3.

codes(Cs) --> string_without(" \t\n()[]",Cs), {Cs\=[]}.
name(A) --> codes(Cs), {atom_codes(A,Cs)}.
expression(X) --> blanks,[35],!,{X=pound}.
expression(X) --> blanks,"(",blanks,children(X),blanks,")",blanks,!.
expression(X) --> blanks,[64],!,{assertz(noticed(at)),X=at}.
expression(X) --> blanks,[126],!,{throw(tilde(X))}.
expression(X) --> blanks,name(X),blanks.
children([X|Xs]) --> expression(X),blanks,children(Xs).
children([]) --> [].

parse(Text,A,Rest) :- string_codes(Text,L),phrase(expression(A),L,Rest).
law(parse(" (hello (to the) world) more",A,R),A-R,[[hello,[to,the],world]-[109,111,114,101]]).
law(parse("(()()a)",A,R),A-R,[[[],[],a]-[]]).
law(parse("(a(b)(c))!",A,R),A-R,[[a,[b],[c]]-[33]]).
law(parse("(a b a b)",A,R),A-R,[[a,b,a,b]-[]]).
law(parse(" ( \t ) ",A,R),A-R,[[]-[]]).
law(parse("(abc) (def)",A,R),A-R,[[abc]-[40,100,101,102,41]]).
law(parse("(a (β) b)",A,R),A-R,[[a,['β'],b]-[]]).
law(parse("(∀ (λ 𐐷) 👋)⟨",A,R),A-R,[['∀',['λ','𐐷'],'👋']-[10216]]).
law((phrase(expression([A]),[40,0,955,41],[]),atom_codes(A,L)),L,[[0,955]]).
law(phrase(expression(_),[40,97,55296,41],_),no,raises(type_error(character_code,55296))).
law(parse("(a 1_2_3 -> x)",A,R),A-R,[[a,'1_2_3','->',x]-[]]).
law(parse("(# x)",A,R),A-R,[[pound,x]-[]]).
law(parse("(",_,_),no,[]).
law(parse("(x(y)",_,_),no,[]).
law(parse(")(",_,_),no,[]).
law(parse("(x)",[y],_),no,[]).
law(parse("(x)x",_,[]),no,[]).
law((parse("(x@y @ z)",A,R),findall(K,retract(noticed(K)),L)),A-R-L,
    [['x@y',at,z]-[]-[at]]).
law(parse("(x (y ~))",_,_),no,throws(tilde(_))).
law((call_cleanup(parse("(x (y z))",A,R),Done=finished),Done==finished),A-R,[[x,[y,z]]-[]]).
law((L=[40,97,41,90,75],L=[_,_,_|Tail],phrase(expression(A),L,R),same_term(R,Tail)),A,[[a]]).
law((freeze(A,assertz(noticed(wake))),parse("(x)",A,R),findall(K,retract(noticed(K)),L)),
    A-R-L,[[x]-[]-[wake]]).
law((parse("((x)(x))",A,[]),A=[X,Y],\+ same_term(X,Y)),yes,[yes]).
law((findall(97,between(1,129,_),Long,[41]),phrase(expression([A]),[40|Long],R),
     atom_length(A,129)),R,[[]]).
law((findall(40,between(1,256,_),Left),findall(41,between(1,256,_),Right),
     append(Left,[120|Right],Codes),phrase(expression(A),Codes,R),unpack(A,256)),R,[[]]).
unpack(x,0).
unpack([X],N) :- N>0,M is N-1,unpack(X,M).

% The second grammar uses different delimiters and passes a value from
% each child to the next. The action changes that value in one branch.
tree(T,I,O) --> blanks,"[",blanks,items(T,I,O),blanks,"]",blanks,!.
tree(T,I,O) --> blanks,[43],!,{T=inc,O is I+1}.
tree(T,I,I) --> blanks,name(T),blanks.
items([T|Ts],I,O) --> tree(T,I,M),blanks,items(Ts,M,O).
items([],I,I) --> [].
read_tree(Text,A,I,O,R) :- string_codes(Text,L), phrase(tree(A,I,O),L,R).
law(read_tree("[a [k k] c]!",A,7,B,R),A-B-R,[[a,[k,k],c]-7-[33]]).
law(read_tree("[+ [a +] b]",A,7,B,R),A-B-R,[[inc,[a,inc],b]-9-[]]).
law((read_tree("[a b]",A,X,Y,R),X==Y,X=live),A-Y-R,[[a,b]-live-[]]).
law((P=ctx(1),read_tree("[a b]",A,P,Q,R),same_term(P,Q)),A-R,[[a,b]-[]]).

% Delimiters, input positions and lengths count scalars. A character
% in the middle of a word is compared as a whole even if the UTF-8
% encoding shares leading bytes with one of the separators.
token(A) --> string_without("⟩ ⟨⟩",Cs),{Cs\=[],atom_codes(A,Cs)}.
angles(A) --> blanks,"⟨",blanks,angled(A),blanks,"⟩",blanks,!.
angles(A) --> blanks,token(A),blanks.
angled([X|Xs]) --> angles(X),blanks,angled(Xs).
angled([]) --> [].
law((string_codes("⟨⟪ ⟨λ𐐷⟩ ∀⟩!",Cs),phrase(angles(A),Cs,R)),A-R,
    [['⟪',['λ𐐷'],'∀']-[33]]).
law((string_codes("⟨xy ⟨z⟩",Cs),phrase(angles(_),Cs,_)),no,[]).

% No grouping license for a goal that acts before the opening test,
% for a missing final cut, or for a different order of children.
talk(X) --> {assertz(noticed(try))},[35],!,{X=pound}.
talk(X) --> "(",talk_list(X),")",!.
talk(X) --> name(X).
talk_list([X|Xs]) --> talk(X),talk_list(Xs).
talk_list([]) --> [].
law((phrase(talk(A),[40,97,41],R),findall(X,retract(noticed(X)),L)),A-R-L,
    [[a]-[]-[try,try,try]]).
ambiguous(X) --> "(",parts(X),")".
ambiguous(other) --> "(a)".
ambiguous(X) --> name(X).
parts([X|Xs]) --> ambiguous(X),parts(Xs).
parts([]) --> [].
law(phrase(ambiguous(A),[40,97,41],R),A-R,[[a]-[],other-[]]).
wrapped(X) --> "(",changed(X),")",!.
wrapped(X) --> name(X).
changed([tag(X)|Xs]) --> wrapped(X),changed(Xs).
changed([]) --> [].
law(phrase(wrapped(A),[40,97,41],R),A-R,[[tag(a)]-[]]).

:- initialization((check_laws(grammar_groups),halt)).
