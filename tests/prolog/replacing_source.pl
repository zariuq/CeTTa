% Expansion sees the replacement prefix. A concurrent reader still
% observes the committed clauses until the end of the load.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic observed/2.

read_text(Id,Text) :-
    setup_call_cleanup(open_string(Text,In),load_files(Id,[stream(In)]),close(In)).
rows(M,L) :- findall(X,clause(M:row(X),_),L).
inspect(I) :-
    rows(edition,Here),
    thread_create((rows(edition,Away),thread_send_message(main,away(Away))),Id,[]),
    thread_join(Id,true),thread_get_message(away(Other)),
    assertz(observed(I,Here-Other)).

before(":- module(edition,[]).\n:- dynamic row/1.\nrow(a).\nrow(b).\nrow(b).\n").
after(":- module(edition,[]).\n:- dynamic row/1.\n:- user:inspect(0).\nrow(a).\n:- user:inspect(1).\nrow(c).\n:- garbage_collect_clauses.\n:- user:inspect(2).\n").
replace :-
    retractall(observed(_,_)),before(Before),read_text(edition,Before),
    after(After),read_text(edition,After).

law((replace,findall(I-P,observed(I,P),L),rows(edition,Now)),L-Now,
    [[0-([]-[a,b,b]),1-([a]-[a,b,b]),2-([a,c]-[a,b,b])]-[a,c]]).
law((replace,findall(X,edition:row(X),L)),L,[[a,c]]).
law((read_text(del_public,":- module(del_public,[]).\n:- public p/0.\np.\n"),
     predicate_property(del_public:p,public),
     read_text(del_public,":- module(del_public,[]).\np.\n"),
     \+predicate_property(del_public:p,public),del_public:p),ok,[ok]).
law((read_text(del_det,":- module(del_det,[]).\n:- det(choice/1).\nchoice(a).\n"),
     predicate_property(del_det:choice(_),det),
     read_text(del_det,":- module(del_det,[]).\nchoice(a).\n"),
     \+predicate_property(del_det:choice(_),det),\+del_det:choice(b)),ok,[ok]).
law((read_text(del_meta,":- module(del_meta,[]).\n:- meta_predicate p(:).\np(G) :- G = _:_ .\n"),
     del_meta:p(x),read_text(del_meta,":- module(del_meta,[]).\np(G) :- G = _:_ .\n"),
     \+predicate_property(del_meta:p(_),meta_predicate(_)),\+del_meta:p(x)),ok,[ok]).
law((read_text(keeps_dynamic,":- module(keeps_dynamic,[]).\n:- dynamic d/1.\nd(a).\n"),
     read_text(keeps_dynamic,":- module(keeps_dynamic,[]).\nd(b).\n"),
     predicate_property(keeps_dynamic:d(_),dynamic),assertz(keeps_dynamic:d(end)),
     findall(Y,keeps_dynamic:d(Y),Ys)),Ys,[[b,end]]).
law((read_text(two_sources_a,":- multifile joined/1.\n:- public joined/1.\njoined(a).\n"),
     read_text(two_sources_b,":- multifile joined/1.\n:- public joined/1.\njoined(b).\n"),
     read_text(two_sources_a,":- multifile joined/1.\njoined(c).\n"),
     predicate_property(joined(_),public),findall(X,joined(X),L),msort(L,Sorted)),
    Sorted,[[b,c]]).

:- initialization((check_laws(replacing_source),halt),main).
