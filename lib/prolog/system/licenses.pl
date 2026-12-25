:- module(system_licenses, [license/0, license/1, license/2, known_licenses/0]).
:- autoload(library(lists)).

/* Under which license each component of a program may be used, and what this
 * means for the program as a whole. A program adds a license of its own as a
 * clause of license:license/3. */
:- multifile license:license/3.
:- dynamic license:license/3, component/2.

/* own(Id, Category, Properties) */
own(gpl, gpl, [ comment('GNU General Public License'), url('http://www.fsf.org/copyleft/gpl.html') ]).
own(gplv2, gpl, [ comment('GNU General Public License, version 2'),
                  url('http://www.fsf.org/copyleft/gpl.html') ]).
own('gplv2+', gpl, [ comment('GNU General Public License, version 2 or later'),
                     url('http://www.fsf.org/copyleft/gpl.html') ]).
own(gplv3, gpl, [ comment('GNU General Public License, version 3'),
                  url('http://www.fsf.org/copyleft/gpl.html') ]).
own(lgpl, lgpl, [ comment('GNU Lesser General Public License'),
                  url('http://www.fsf.org/copyleft/lesser.html') ]).
own(lgplv2, lgpl, [ comment('GNU Lesser General Public License, version 2'),
                    url('http://www.fsf.org/copyleft/lesser.html') ]).
own('lgplv2+', lgpl, [ comment('GNU Lesser General Public License, version 2 or later'),
                       url('http://www.fsf.org/copyleft/lesser.html') ]).
own(lgplv3, lgpl, [ comment('GNU Lesser General Public License, version 3'),
                    url('http://www.fsf.org/copyleft/lesser.html') ]).
own(gpl_swipl, lgpl, [ comment('SWI-Prolog Prolog Source License for versions up to 7.3.32'),
                       url('http://www.swi-prolog.org/license-old.html') ]).
own(swipl, lgpl, [ comment('SWI-Prolog Prolog Source License for versions up to 7.3.32'),
                   url('http://www.swi-prolog.org/license-old.html') ]).
own(guile, lgpl, [ comment('License for Guile'),
                   url('https://www.gnu.org/software/guile/docs/docs-1.6/guile-ref/Guile-License.html') ]).
own(gnu_ada, lgpl, [ comment('The license of the run-time units of the GNU Ada compiler'),
                     url('https://en.wikipedia.org/wiki/GNAT#License') ]).
own(x11, permissive, [ comment('The X11 license'), url('http://www.x.org/terms.htm') ]).
own(expat, permissive, [ comment('Expat license'), url('http://www.jclark.com/xml/copying.txt') ]).
own(sml, permissive, [ comment('Standard ML of New Jersey Copyright License'),
                       url('http://cm.bell-labs.com/cm/cs/what/smlnj/license.html') ]).
own(public_domain, permissive, [ comment('Unrestricted Public domain') ]).
own(cryptix, permissive, [ comment('The Cryptix General License'),
                           url('http://www.cryptix.org/docs/license.html') ]).
own(bsd, permissive, [ comment('The modified BSD license'),
                       url('http://www.xfree86.org/3.3.6/COPYRIGHT2.html#5') ]).
own(mit, permissive, [ comment('The MIT License'), url('https://en.wikipedia.org/wiki/MIT_License') ]).
own(zlib, permissive, [ comment('The license of ZLib'),
                        url('http://www.gzip.org/zlib/zlib_license.html') ]).
own(sleepycat, gpl, [ comment('Sleepycat License (Berkeley DB up to 5.3)'),
                      url('https://opensource.org/license/sleepycat') ]).
own(agpl, gpl, [ comment('Affero General Public License'),
                 url('http://www.gnu.org/licenses/agpl-3.0.en.html') ]).
own(lgpl_compatible, lgpl, [ comment('Other LGPL compatible license') ]).
own(gpl_compatible, gpl, [ comment('Other GPL and not LGPL compatible license') ]).
own(permissive, permissive, [ comment('Other permissive license') ]).
own(asl2, permissive, [ comment('Apache License 2.0'), url('http://www.apache.org/licenses/LICENSE-2.0') ]).
own(epl, copyleft, [ comment('Eclipse Public License 1.0'),
                     url('https://www.eclipse.org/legal/epl-v10.html'), gpl_compatible(false) ]).
own(eplv2, copyleft, [ comment('Eclipse Public License 2.0'),
                       url('https://www.eclipse.org/legal/epl-2.0/') ]).

known(Id, Category, Properties) :- own(Id, Category, Properties).
known(Id, Category, Properties) :- license:license(Id, Category, Properties).

/* license(?Id): the license of the text that is being loaded. */
license(Id) :-
    ( '$load_context'(file, File) -> true ; File = '<unknown file>' ),
    license(Id, File).

license(Id, Component) :-
    ( known(Id, _, _) -> true ; print_message(warning, unknown_license(Id)) ),
    ( component(Id0, Component0), Id0-Component0 =@= Id-Component -> true
    ; assertz(component(Id, Component)) ).

known_licenses :-
    findall(license(Id,Category,Properties), known(Id, Category, Properties), Licenses),
    print_message(informational, known_licenses(Licenses)).

/* What the components of the program demand. */
license :-
    components(gpl, Gpl), components(lgpl, Lgpl),
    by_license(copyleft, Copyleft), by_license(permissive, Permissive),
    by_license(proprietary, Proprietary),
    (   used(Id, _), known(Id, gpl, Properties), \+ memberchk(gpl_compatible(_), Properties),
        used(Id1, _), known(Id1, _, Properties1), memberchk(gpl_compatible(false), Properties1)
    ->  Conflict = true
    ;   Conflict = false
    ),
    print_message(informational, license(Gpl, Lgpl, Copyleft, Conflict, Permissive, Proprietary)).

/* What no license is known for may be anybody's. */
category(Id, Category) :-
    (   known(Id, Category0, _), memberchk(Category0, [gpl,lgpl,copyleft,permissive])
    ->  Category = Category0
    ;   Category = proprietary
    ).

used(Id, Component) :- component(Id, Component).
used(lgpl, libgmp) :- catch(( X is 2**100, integer(X) ), error(_, _), fail).

components(Category, Components) :-
    findall(Component, ( used(Id, Component), category(Id, Category) ), Found),
    sort(Found, Components).

by_license(Category, Groups) :-
    findall(Id, ( used(Id, _), category(Id, Category) ), Found),
    sort(Found, Ids),
    findall(Id-Components, ( member(Id, Ids), findall(C, used(Id, C), Cs), sort(Cs, Components) ), Groups).

:- multifile prolog:message//1.
prolog:message(unknown_license(Id)) -->
    [ 'The license "~w" is not known.  You can list the known '-[Id], nl,
      'licenses using ?- known_licenses. or add information about this license \c
       by extending license:license/3.' ].
prolog:message(known_licenses(Licenses)) -->
    [ 'The following license identifiers may be used in license/2', nl, nl ],
    known_lines(Licenses).
prolog:message(license(Gpl, Lgpl, Copyleft, Conflict, _, Proprietary)) -->
    [ 'CeTTa is covered by the MIT License.' ],
    general_lines(Gpl, Lgpl), copyleft_lines(Copyleft), conflict_lines(Conflict),
    proprietary_lines(Proprietary, Conflict).

known_lines([]) --> [].
known_lines([license(Id,Category,Properties)|Licenses]) -->
    (   { memberchk(comment(Comment), Properties) }
    ->  [ '  ~w (category ~w): ~w'-[Id,Category,Comment] ]
    ;   [ '  ~w (category ~w)'-[Id,Category] ]
    ),
    url_line(Properties),
    ( { Licenses == [] } -> [] ; [ nl, nl ] ),
    known_lines(Licenses).

url_line(Properties) -->
    ( { memberchk(url(Url), Properties) } -> [ nl, '    (see ~w)'-[Url] ] ; [] ).

/* The conditions of the GPL take in those of the LGPL. */
general_lines([], []) --> !.
general_lines([], Lgpl) --> !,
    [ nl, nl,
      'This program contains components covered by the GNU Lesser', nl,
      'Public License.  Distribution of this program is subject to', nl,
      'additional conditions.  These components are:', nl ],
    component_lines(Lgpl).
general_lines(Gpl, _) -->
    [ nl, nl,
      'This program contains components covered by the GNU General', nl,
      'Public License, which therefore apply to the entire program.', nl,
      'These components are:', nl ],
    component_lines(Gpl).

copyleft_lines([]) --> !.
copyleft_lines(Groups) -->
    [ nl, nl, nl,
      'This program contains components covered by a copyleft license', nl,
      'that applies to these components only.  Distributing this', nl,
      'program in binary form requires making the source of these', nl,
      'components available.  Modifications to them must be published', nl,
      'under the same license.  These components are:' ],
    group_lines(Groups).

conflict_lines(false) --> [].
conflict_lines(true) -->
    [ nl, nl, nl,
      'The license of some of the copyleft components above is not', nl,
      'compatible with the GNU General Public License.  This program', nl,
      'may therefore not be distributed.' ].

proprietary_lines([], _) --> !.
proprietary_lines(Groups, Conflict) -->
    ( { Conflict == true } -> [ nl ] ; [ nl, nl ] ),
    [ 'This program contains components with proprietary licenses:' ],
    group_lines(Groups).

component_lines([]) --> [].
component_lines([Component|Components]) -->
    [ nl, '    ~w'-[Component] ], component_lines(Components).

group_lines([]) --> [].
group_lines([Id-Components|Groups]) -->
    { known(Id, _, Properties) -> true ; Properties = [] },
    { memberchk(comment(Comment), Properties) -> true ; Comment = Id },
    [ nl, nl, '  The following components are covered by the "~w" license'-[Comment] ],
    url_line(Properties),
    component_lines(Components),
    group_lines(Groups).
