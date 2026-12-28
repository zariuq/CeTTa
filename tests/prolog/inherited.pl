% Names that a module has from the modules it inherits from. When a call in a
% clause has found the definition there, the name stands for that definition in
% the module of the call, as if it had been imported.
:- use_module(laws).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
user:message_hook(_, _, _).                       % nothing is shown

% Base has Name(base), M inherits from Base, and a clause of M calls Name/1.
given(M, Name, Base) :-
    Fact =.. [Name, base], assertz(Base:Fact), set_module(M:base(Base)), calling(M, Name).
calling(M, Name) :- Goal =.. [Name, X], assertz(M:(calls(Name, X) :- Goal)).
call_it(M, Name) :- forall(M:calls(Name, _), true).
bound(M, Name, Base) :- given(M, Name, Base), call_it(M, Name).
% Is the name one of M itself?
has(M, Name, Has) :- ( current_predicate(M:N/1), N == Name -> Has = yes ; Has = no ).
values(M, Name, L) :- G =.. [Name, X], findall(X, catch(M:G, error(E, _), X = E), L).
outcome(G, O) :- catch(( G -> O = yes ; O = no ), error(E, _), O = E).

% It is the call that binds the name, not the clause.
law(( given(m1, p1, user), has(m1, p1, A), call_it(m1, p1), has(m1, p1, B) ), A-B, [no-yes]).
law(( given(m2, p2, b2), has(m2, p2, A), call_it(m2, p2), has(m2, p2, B) ), A-B, [no-yes]).
law(( given(m3, p3, user), \+ transaction(( call_it(m3, p3), fail )), has(m3, p3, A) ), A, [yes]).
law(( given(m4, p4, user), predicate_property(m4:p4(_), imported_from(A)), call_it(m4, p4),
      predicate_property(m4:p4(_), imported_from(B)) ), A-B, [user-user]).

% Before it the module can define the name itself, after it adds to the definition.
law(( given(c1, d1, user), assertz(c1:d1(own)), values(c1, d1, L), values(user, d1, U) ), L-U, [[own]-[base]]).
law(( bound(c2, d2, user), assertz(c2:d2(more)), values(c2, d2, L), values(user, d2, U) ), L-U,
    [[base, more]-[base, more]]).
law(( bound(c3, d3, b3), asserta(c3:d3(more)), values(c3, d3, L), values(b3, d3, U) ), L-U,
    [[more, base]-[more, base]]).
law(( bound(c4, d4, b4), retract(c4:d4(X)), values(c4, d4, L), values(b4, d4, U) ), X-L-U, [base-[]-[]]).
law(( bound(c5, d5, user), retractall(c5:d5(_)), values(c5, d5, L), values(user, d5, U) ), L-U, [[]-[]]).
law(( bound(c6, d6, user), clause(c6:d6(_), true, R), erase(R), values(user, d6, U) ), U, [[]]).

% It can no longer be declared or defined there.
declared(dynamic(PI), PI, _).
declared(multifile(PI), PI, _).
declared(discontiguous(PI), PI, _).
declared(public(PI), PI, _).
declared(table(PI), PI, _).
declared(meta_predicate(Head), _, Head).
law(( bound(e1, f1, user), declared(D, f1/1, f1(?)), outcome(e1:D, O) ), D-O,
    [dynamic(f1/1)-permission_error(redefine, imported_procedure, f1/1),
     multifile(f1/1)-permission_error(redefine, imported_procedure, f1/1),
     discontiguous(f1/1)-permission_error(redefine, imported_procedure, f1/1),
     public(f1/1)-permission_error(redefine, imported_procedure, f1/1),
     table(f1/1)-permission_error(redefine, imported_procedure, f1/1),
     meta_predicate(f1(?))-permission_error(redefine, imported_procedure, f1/1)]).
law(( bound(e2, f2, b5), outcome(e2:dynamic(f2/1), O), values(e2, f2, L) ), O-L,
    [permission_error(redefine, imported_procedure, b5:f2/1)-[base]]).
law(( given(e3, f3, user), outcome(e3:dynamic(f3/1), O), values(e3, f3, L), values(user, f3, U) ), O-L-U,
    [yes-[]-[base]]).

text(Name, Lines) :-
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open_string(Text, S), load_files(Name, [stream(S)]), close(S)).
law(( bound(e4, f4, user), text(e4, [":- module(e4, []).", "f4(own).", "other4(own)."]),
      values(e4, f4, L), values(e4, other4, Os), values(user, f4, U) ), L-Os-U, [[base]-[own]-[base]]).
law(( given(e5, f5, user), text(e5, [":- module(e5, []).", "f5(own)."]), values(e5, f5, L),
      values(user, f5, U) ), L-U, [[own]-[base]]).

% As with an import, the module can export the name, and import only the same.
law(( bound(i1, j1, user), outcome(i1:export(j1/1), O), i2:import(i1:j1/1), values(i2, j1, L) ), O-L, [yes-[base]]).
law(( bound(i3, j3, user), assertz(o3:j3(other)), o3:export(j3/1), outcome(i3:import(o3:j3/1), O),
      values(i3, j3, L) ), O-L, [permission_error(import_into(i3), procedure, o3:j3/1)-[base]]).
law(( given(i4, j4, user), assertz(o4:j4(other)), o4:export(j4/1), outcome(i4:import(o4:j4/1), O),
      values(i4, j4, L) ), O-L, [yes-[other]]).
law(( bound(i5, j5, b6), outcome(i5:import(b6:j5/1), O), values(i5, j5, L) ), O-L, [yes-[base]]).

% Later bases don't change it, nor what the old one goes through.
law(( bound(k1, l1, user), assertz(b7:l1(new)), set_module(k1:base(b7)), values(k1, l1, L) ), L, [[base]]).
law(( given(k2, l2, user), assertz(b8:l2(new)), set_module(k2:base(b8)), values(k2, l2, L) ), L, [[new]]).
law(( bound(k3, l3, b9), abolish(b9:l3/1), values(k3, l3, L), assertz(b9:l3(again)), values(k3, l3, L2) ), L-L2,
    [[existence_error(procedure, b9:l3/1)]-[again]]).
law(( bound(k4, l4, user), abolish(k4:l4/1), values(user, l4, U), assertz(k4:l4(own)), values(k4, l4, L) ), U-L,
    [[base]-[own]]).

% The goals of a clause bind their names wherever a control construct has them,
% goals that are given to another predicate do not.
:- dynamic counted/1.
counted(0).
fresh(Name) :- retract(counted(N0)), N is N0+1, assertz(counted(N)), atom_concat(q, N, Name).
form(plain, G, _, G).
form(second, G, _, (true, G)).
form(cut, G, _, (G, !)).
form(either, G, _, (G ; fail)).
form(or, G, _, (fail ; G)).
form(if, G, _, (G -> true ; true)).
form(then, G, _, (true -> G ; true)).
form(else, G, _, (fail -> true ; G)).
form(soft_if, G, _, (G *-> true ; true)).
form(not, G, _, (\+ \+ G)).
form(inside, G, _, findall(x, ( G, true ), _)).
form(caught, G, _, catch(( true, G ), _, true)).
form(unreached, G, _, ( fail, G ; true )).
form(call, G, _, call(G)).
form(call_with, _, N, call(N, _)).
form(once, G, _, once(G)).
form(ignore, G, _, ignore(G)).
form(findall, G, _, findall(x, G, _)).
form(forall, G, _, forall(G, true)).
form(catch, G, _, catch(G, _, true)).
form(cleanup, G, _, setup_call_cleanup(true, G, true)).
form(maplist, _, N, maplist(N, [base])).
form(variable, G, _, ( V = G, V )).
law(( form(What, G, N, B), fresh(N), G =.. [N, _], Fact =.. [N, base], assertz(Fact), assertz(forms:(N :- B)),
      once(forms:N), has(forms, N, Has) ), What-Has,
    [plain-yes, second-yes, cut-yes, either-yes, or-yes, if-yes, then-yes, else-yes, soft_if-yes, not-yes, inside-yes,
     caught-yes, unreached-no, call-no, call_with-no, once-no, ignore-no, findall-no, forall-no, catch-no, cleanup-no,
     maplist-no, variable-no]).
law(( assertz(r1(base)), assertz(s1:(t1 :- s2:r1(_))), s1:t1, has(s1, r1, A), has(s2, r1, B) ), A-B, [no-yes]).
law(( assertz(r2(base)), assertz(s3:(t2 :- s4:s5:r2(_))), s3:t2, has(s4, r2, A), has(s5, r2, B) ), A-B, [no-yes]).

% A library that is loaded for a call belongs to the module that calls.
law(( assertz(u1:(v1 :- partition([X]>>(X > 1), [1, 2], _, _))), u1:v1,
      predicate_property(u1:partition(_, _, _, _), imported_from(L)), outcome(u1:dynamic(partition/4), O) ), L-O,
    [apply-permission_error(redefine, imported_procedure, apply:partition/4)]).

% A name that nobody defines.
law(( assertz(w1:(x1 :- nobody_has_it(1))), findall(H, predicate_property(w1:H, undefined), L) ), L, [[nobody_has_it(_)]]).
law(( assertz(w2:(x2 :- nobody_has_it2(1))), outcome(w2:x2, O), assertz(nobody_has_it2(1)), outcome(w2:x2, O2),
      findall(H, predicate_property(w2:H, undefined), L) ), O-O2-L,
    [existence_error(procedure, w2:nobody_has_it2/1)-yes-[]]).
law(( outcome(w3:nobody_has_it3, O), ( current_module(w3) -> There = yes ; There = no ) ), O-There,
    [existence_error(procedure, w3:nobody_has_it3/0)-yes]).

:- initialization(( check_laws('inherited names'), halt )).
