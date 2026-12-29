:- use_module(laws).
:- use_module(library(prolog_clause)).
:- use_module(library(prolog_breakpoints)).
:- use_module(library(readutil)).

% Every range can be interpreted without knowing the width of an
% instruction. The positions of the entry, controls and exit are public.
leaf(a).
report(X) :- integer(X), !, consume(X).
consume(_).
whole(X) :- X = foo(_), writeln(X).
nested(bar(X)) :- X = foo(_), writeln(X).
choices(X) :- ( X == hello -> ok(X) ; fail ).
late(G,X) :- call(G,X), final(X).
member_of(X) :- lists:member(X,[a,b]).
neg(X) :- \+ ok(X).
guarded(X), atom(X) => consume(X).
pattern(X), X=foo(N), atom(N) => consume(N).
matching(X) => X=a-b, consume(X).
ok(_).
final(_).
:- style_check(-no_effect).
folded :- ok(a), _ = hello, ok(b).
reflexive :- ok(a), X = X.
branch :- ok(a), (_ = hello ; ok(b)).
retained(X) :- ok(a), X = hello, ok(b).
data :- ok(a), consume(_ = hello).
:- style_check(+no_effect).

info(H,B,P) :- clause(H,_,R),clause_info(R,_,P,_,[body(B)]).

locations(H, Parts) :-
    clause(H,_,Ref), clause_info(Ref,File,Layout,_),
    read_file_to_string(File, Text, []),
    findall(Fragment,
        ( '$break_pc'(Ref,_,End), '$clause_term_position'(Ref,End,Path),
          prolog_breakpoints:range(Path,Layout,Place),
          arg(1,Place,First), arg(2,Place,Last), Length is Last-First,
          sub_string(Text,First,Length,_,Fragment) ), Parts).
calls(H, Goals) :-
    clause(H,_,Ref), findall(PI,
        ( '$break_pc'(Ref,At,_), '$fetch_vm'(Ref,At,_,Label), called(Label,PI) ), Goals).
called(i_call(PI), PI).
called(i_depart(PI), PI).
called(i_callm(_,PI), PI).
called(i_departm(_,PI), PI).

law(locations(leaf(_),L), L, [[]]).
law((info(folded,(ok(a), true, ok(b)),P),
     P=term_position(_,_,_,_,[_,term_position(_,_,_,_,[_,term_position(_,_,_,_,[I-J,_])])]),
     N is J-I),N,[9]).
law(info(reflexive,B,_),B,[(ok(a),true)]).
law(info(branch,B,_),B,[(ok(a),(true;ok(b)))]).
law(info(retained(_),B,_),B,[(ok(a),_=hello,ok(b))]).
law(info(data,B,_),B,[(ok(a),consume(_=hello))]).
law(locations(report(_),L), L, [["report(X)","integer(X)","!","consume(X)","."]]).
law(locations(whole(_),L), L, [["whole(X)","writeln(X)","."]]).
law(locations(nested(_),L), L, [["nested(bar(X))","X = foo(_)","writeln(X)","."]]).
law(locations(choices(_),L), L, [["choices(X)","X == hello","ok(X)","fail","."]]).
law(locations(late(_,_),L), L, [["late(G,X)","call(G,X)","final(X)","."]]).
law(locations(neg(_),L), L, [["neg(X)","ok(X)","."]]).
law(locations(member_of(_),L), L, [["member_of(X)","lists:member(X,[a,b])","."]]).
law(calls(choices(_),L), L, [[ok/1]]).
law(calls(member_of(_),L), L, [[lists:member/2]]).
law((locations(guarded(_),L),append(_,["atom(X)","=>","consume(X)","."],L)),x,[x]).
law((locations(pattern(_),L),append(_,["atom(N)","=>","consume(N)","."],L)),x,[x]).
law((locations(matching(_),L),append(_,["X=a-b","consume(X)","."],L)),x,[x]).
law((clause(report(_),_,R),findall(P-E,'$break_pc'(R,P,E),Sites),
     garbage_collect, member(P-E,Sites), '$clause_term_position'(R,E,Path),
     '$fetch_vm'(R,P,_,_), calls(neg(_),_), '$clause_term_position'(R,E,Path)),
    Path, [[1],[2,1],[2,2,1],[2,2,2],exit]).
law((clause(report(_),_,R),'$fetch_vm'(R,99999,_,_)), no, raises(domain_error(program_counter,99999))).
law((clause(report(_),_,R),'$clause_term_position'(R,99999,_)), no,
    raises(domain_error(program_counter,99999))).

:- initialization(( check_laws(source_sites), halt )).
