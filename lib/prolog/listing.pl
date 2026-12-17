:- module(prolog_listing, [listing/1, portray_clause/1, portray_clause/2]).

listing(Name/Arity) :- !, functor(Head, Name, Arity), show_clauses(Head).
listing(Name) :- atom(Name), !,
    forall(current_predicate(Name/Arity), (functor(H, Name, Arity), show_clauses(H))).
listing(Head) :- show_clauses(Head).

show_clauses(Head) :- forall(clause(Head, Body),
    (Body == true -> portray_clause(Head) ; portray_clause((Head :- Body)))).

portray_clause(Term) :- writeq(Term), put_char('.'), nl.
portray_clause(current_output, Term) :- !, portray_clause(Term).
portray_clause(Stream, Term) :- writeq(Stream, Term), put_char(Stream,'.'), nl(Stream).
