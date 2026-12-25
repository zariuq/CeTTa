% The licenses of the components of a program and what they demand together.
% Every law sees the components of the ones before it.
:- use_module(laws).
:- discontiguous law/3.

:- multifile license:license/3.
license:license(own, permissive, [comment('Own license'), url('http://example.org/own')]).
license:license(closed, proprietary, [comment('Closed')]).
license:license(odd, nosuchcategory, [comment('Odd')]).
license:license(plain, copyleft, []).

:- license(mit).
:- license(mit).

:- dynamic told/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
user:message_hook(Message, Kind, Lines) :- concerns(Message), assertz(told(Message, Kind, Lines)).
concerns(license(_, _, _, _, _, _)).
concerns(known_licenses(_)).
concerns(unknown_license(_)).
messages(Goal, Told) :- retractall(told(_, _, _)), call(Goal), findall(M-K, retract(told(M, K, _)), Told).
text(Goal, Text) :-
    retractall(told(_, _, _)), call(Goal), retract(told(_, _, Lines)),
    with_output_to(string(Text), print_message_lines(current_output, '', Lines)).

/* What license/0 finds, but for the library that the system itself may use. */
found(G, Ls, C, Conflict, Ps, Os) :-
    messages(license, [license(G, Ls0, C, Conflict, Ps0, Os)-informational]),
    subtract(Ls0, [libgmp], Ls),
    findall(I-Files, ( member(I-Fs, Ps0), findall(F, ( member(F0, Fs), named(F0, F) ), Files) ), Ps).
named(F0, F) :- ( atom(F0) -> file_base_name(F0, F) ; F = F0 ).

law(found(G, L, C, X, P, O), [G,L,C,X,P,O], [[[],[],[],false,[mit-['licenses.pl']],[]]]).
law(license(lgpl, b), x, [x]).
law(found(_, L, _, X, _, _), L-X, [[b]-false]).
law((license(epl, c), found(_, _, C, X, _, _)), C-X, [[epl-[c]]-false]).
law((license(gpl, a), found(G, _, _, X, _, _)), G-X, [[a]-true]).
law((license(own, d), license(own, "s"), license(own, f(x)), license(own, 1), found(_, _, _, _, P, _)), P,
    [[mit-['licenses.pl'], own-[1,"s",d,f(x)]]]).
law((license(closed, e), found(_, _, _, _, _, O)), O, [[closed-[e]]]).
law((license(odd, e), found(_, _, _, _, _, O)), O, [[closed-[e],odd-[e]]]).
law((license(plain, e), found(_, _, C, _, _, _)), C, [[epl-[c],plain-[e]]]).
law(messages(license(nosuch, e), M), M, [[unknown_license(nosuch)-warning]]).
law(messages(license(gpl, e), M), M, [[]]).
law(found(G, _, _, _, _, O), G-O, [[a,e]-[closed-[e],nosuch-[e],odd-[e]]]).
law(license(gpl), x, [x]).
law(found(G, _, _, _, _, _), G, [['<unknown file>',a,e]]).
law(license(X), X, [gpl]).
law(license(X, a), X, [gpl]).
law((messages(known_licenses, [known_licenses(L)-informational]), member(license(I,own,_), L)), I, []).
law((messages(known_licenses, [known_licenses(L)-informational]), member(license(I,C,_), L),
     memberchk(I, [gpl,agpl,lgpl,mit,epl,own,odd])), I-C,
    [gpl-gpl, lgpl-lgpl, mit-permissive, agpl-gpl, epl-copyleft, own-permissive, odd-nosuchcategory]).

law((text(license(nosuch, e), T)), T,
    ["The license \"nosuch\" is not known.  You can list the known \nlicenses using ?- known_licenses. or add information about this license by extending license:license/3.\n"]).
law((text(license, T), sub_string(T, B, _, 0, "This program contains components covered by a copyleft license
that applies to these components only.  Distributing this
program in binary form requires making the source of these
components available.  Modifications to them must be published
under the same license.  These components are:

  The following components are covered by the \"Eclipse Public License 1.0\" license
    (see https://www.eclipse.org/legal/epl-v10.html)
    c

  The following components are covered by the \"plain\" license
    e


The license of some of the copyleft components above is not
compatible with the GNU General Public License.  This program
may therefore not be distributed.
This program contains components with proprietary licenses:

  The following components are covered by the \"Closed\" license
    e

  The following components are covered by the \"nosuch\" license
    e

  The following components are covered by the \"Odd\" license
    e
"), B > 0), x, [x]).
law((text(license, T), sub_string(T, _, _, _, "This program contains components covered by the GNU General
Public License, which therefore apply to the entire program.
These components are:

    <unknown file>
    a
    e


This program")), x, [x]).
law((text(known_licenses, T), sub_string(T, _, _, 0, "
  own (category permissive): Own license
    (see http://example.org/own)

  closed (category proprietary): Closed

  odd (category nosuchcategory): Odd

  plain (category copyleft)
")), x, [x]).

:- initialization(( check_laws(licenses), halt )).
