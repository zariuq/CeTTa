:- use_module(laws).
:- use_module(library(prolog_xref)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- use_module(library(aggregate)).
:- discontiguous law/3.

/* What a source defines, calls and says about itself, without loading it. The sources are files in a
 * directory of their own. */
:- dynamic place/1.
:- initialization(( tmp_file(references, D), make_directory(D), assertz(place(D)) )).
:- at_halt(( place(D), delete_directory_and_contents(D) )).
:- use_module(library(filesex), [delete_directory_and_contents/1]).

/* written(+Name, +Lines, -File) */
written(Name, Lines, File) :-
    place(D), atomic_list_concat([D, /, Name, '.pl'], File),
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open(File, write, Out), ( write(Out, Text), nl(Out) ), close(Out)).
/* read_as(+Lines, -File): a source that has been read */
read_as(Lines, File) :- read_as(source, Lines, [silent(true)], File).
read_as(Name, Lines, Options, File) :-
    written(Name, Lines, File), xref_clean(File), xref_source(File, Options).
/* what a source defines, as Name/Arity-How, and what it calls, as Line-By-Called; files without their
 * directory */
defined(F, L) :- findall(P-H, ( xref_defined(F, G, H0), indicated(G, P), short(H0, H) ), L0),
sort(L0, L).
called(F, L) :-
    findall(Line-B-P,
            ( xref_called(F, G, By, _, Line0), short(Line0, Line), by(By, B), indicated(G, P) ), L0),
    sort(L0, L).
called(F, From, L) :- called(F, L0), findall(P, member(_-From-P, L0), L1), sort(L1, L).
by('<directive>'(Line), directive(Line)) :- !.
by('<public>'(_), public) :- !.
by(By, B) :- indicated(By, B).
indicated(M:G, M:P) :- !, indicated(G, P).
indicated(G, N/A) :- functor(G, N, A).
short(File:Line, Name:Line) :- !, file_base_name(File, Name).
short(imported(File), imported(Name)) :- !, file_base_name(File, Name).
short(H0, H) :- H0 =.. [K, File:Line], !, file_base_name(File, Name), H =.. [K, Name:Line].
short(H, H).

law(( read_as([':- module(m, [a/1, b//1, op(700, xfx, ===)]).', 'a(X) :- c(X), d.', 'c(1).',
     'c(2) :- a(3).', ':- dynamic e/1, f/2.', ':- multifile h/1, user:portray/1.', ':- public d/0.',
     'd.', 'b(X) --> [X], i.', 'i --> [].', ':- discontiguous c/1.', 'n:j(X) :- a(X).', 'n:k.',
     'l(X), X > 1 => a(X).', 'l(_) => true.'], F), defined(F, L),
     findall(P, ( xref_exported(F, G), indicated(G, P) ), Es), findall(M, xref_module(F, M), Ms),
     findall(O, xref_op(F, O), Os) ), L-Es-Ms-Os,
    [[a/1-local(2), b/3-dcg, b/3-local(9), c/1-local(3), d/0-local(8), d/0-(public 7), e/1-(dynamic 5),
     f/2-(dynamic 5), h/1-(multifile 6), i/2-dcg, i/2-local(10), l/1-local(14), (n:j/1)-local(12),
     (n:k/0)-local(13), (user:portray/1)-(multifile 6)]-[a/1, b/3]-[m]-[op(700, xfx, ===)]]).
law(( read_as(['a :- b, ( c -> d ; e ), \\+ f, !.',
     'a :- ( g *-> h ; i ), true, X = 1, X > 0, atom(X).',
     'a :- findall(X, j(X), _), forall(k, l), maplist(m, [1]), call(n, 1, 2), call(o(1), 2).',
     'a :- catch(p, _, q), once(r), ignore(s), not(t), setof(X-Y, Z^u(X, Y, Z), _).',
     'a :- aggregate_all(count, v, _), phrase(w, _), phrase(( x, { y } ), _), foldl(z, [], 0, _).'], F),
     called(F, a/0, L) ), L,
    [[aggregate_all/3, b/0, c/0, d/0, e/0, f/0, foldl/4, g/0, h/0, i/0, j/1, k/0, l/0, m/1, maplist/2,
     n/2, o/2, p/0, q/0, r/0, s/0, t/0, u/3, v/0, w/2, x/2, y/0, z/3]]).
law(( read_as(['a(X) :- X, call(X), G = b(1), call(G), G.', 'c :- ( x -> G = d ; G = e ), f, G.',
     'g :- ( G = h(1) ; G = i ), call(G, 2).', 'j(X) :- m:k(X), n:findall(1, l, _).', 'q :- q, q.',
     'r :- s(1).', 'r :- s(2), s(3).'], F), findall(By-L,
     ( member(By, [a/1, c/0, g/0, q/0, r/0]), called(F, By, L) ), Ls), called(F, j/1, Js),
     memberchk(m:k/1, Js), findall(Line, ( xref_called(F, s(_), r, _, Line) ), Lines),
     findall(x, xref_called(F, s(_), r), Xs) ), Ls-Lines-Xs,
    [[a/1-[b/1], c/0-[d/0, e/0, f/0, x/0], g/0-[h/2, i/1], q/0-[q/0], r/0-[s/1]]-[6, 7]-[x]]).
law(( numlist(1, 12, Ns), maplist([N, S]>>format(atom(S), '( x~d -> G = y(~d) ; true )', [N, N]), Ns,
     Ss), atomic_list_concat(Ss, ', ', S), atomic_list_concat(['a :- ', S, ', G.'], T),
     atomic_list_concat(Ss, ' ; ', S1), atomic_list_concat(['b :- ( ', S1, ' ), G.'], T1), read_as([T,
     T1, 'c :- ( G = d1 ; G = d2, true ; G = m:d3, G ; true ), G, ( H = G ; H = d4 ), H.',
     'e(G) :- ( G = f, G ; true ), once(G).'], F), findall(By-L,
     ( member(By, [a/0, b/0, c/0, e/1]), called(F, By, L) ), Ls) ), Ls,
    [[a/0-[x1/0, x10/0, x11/0, x12/0, x2/0, x3/0, x4/0, x5/0, x6/0, x7/0, x8/0, x9/0, y/1], b/0-[x1/0,
     x10/0, x11/0, x12/0, x2/0, x3/0, x4/0, x5/0, x6/0, x7/0, x8/0, x9/0, y/1],
     c/0-[d1/0, d2/0, d4/0, m:d3/0], e/1-[f/0]]]).

/* Directives, and conditions with what they depend on. */
law(( read_as([':- a, b(1).', ':- initialization(c).', ':- initialization((d, e), main).', '?- f.',
     ':- use_module(library(lists)).', ':- set_prolog_flag(double_quotes, codes).',
     ':- style_check(-singleton).', ':- public g/1.', 'g(_).', ':- m:h.'], F), called(F, L),
     findall(Fl-V-N, xref_prolog_flag(F, Fl, V, N), Fs) ), L-Fs,
    [[1-directive(1)-a/0, 1-directive(1)-b/1, 2-directive(2)-c/0, 3-directive(3)-d/0,
     3-directive(3)-e/0, 4-directive(4)-f/0, 8-(public)-g/1,
     10-directive(10)-(m:h/0)]-[double_quotes-codes-6]]).
law(( read_as(['a :- x1.', ':- if(foo(1)).', 'b :- x2.', ':- elif(bar).', 'b :- x3.', ':- else.',
     'b :- x4.', ':- endif.', ':- if(foo(2)).', ':- if(baz).', 'c :- x5.', ':- endif.', 'c :- x6.',
     ':- endif.', 'd :- x7.'], F), findall(P-Cond, ( xref_called(F, G, By, Cond),
     By \= '<directive>'(_), indicated(G, P) ), L), called(F, L1),
     findall(N-P, member(N-directive(_)-P, L1), Ds) ), L-Ds,
    [[x1/0-true, x2/0-foo(1), x3/0-(\+foo(1), bar), x4/0-(\+ (\+foo(1), bar)), x5/0-(baz, foo(2)),
     x6/0-foo(2), x7/0-true]-[2-foo/1, 4-bar/0, 9-foo/1, 10-baz/0]]).

/* Which calls are noted */
law(( member(Which, [all, non_iso, non_built_in]), read_as(source,
     ['a :- b, append(X, X, X), atom_length(X, _), succ_or_zero(X).',
     'a :- succ(X, _), writeq(X), is_list(X).'], [silent(true), register_called(Which)], F),
     called(F, a/0, L) ), Which-L,
    [all-[append/3, atom_length/2, b/0, is_list/1, succ/2, succ_or_zero/1, writeq/1],
     non_iso-[append/3, b/0, is_list/1, succ/2, succ_or_zero/1],
     non_built_in-[append/3, b/0, succ_or_zero/1]]).
law(( member(Os, [[], [silent(true), comments(ignore)], [process_include(false), silent(true)],
     [module(given), silent(true)]]),
     read_as(source, ['%! a is det.', '%  Something.', 'a :- b.'], Os, F),
     findall(O, xref_option(F, O), Os1), findall(M, xref_mode(F, _, M), Ms),
     findall(M, xref_module(F, M), Ns) ), Os1-Ms-Ns,
    [[silent(false), register_called(non_built_in), comments(collect), process_include(true)]-[det]-[],
     [silent(true), comments(ignore), register_called(non_built_in), process_include(true)]-[]-[],
     [process_include(false), silent(true), register_called(non_built_in), comments(collect)]-[det]-[],
     [module(given), silent(true), register_called(non_built_in), comments(collect),
     process_include(true)]-[det]-[]]).
law(( member(G, [xref_source(_), xref_source(nofile), xref_source(nofile, foo),
     xref_source(nofile, [register_called(foo)]), xref_clean(nofile), xref_defined(nofile, _, _),
     xref_called(nofile, _, _), xref_module(nofile, _)]),
     catch(( G -> R = yes ; R = no ), error(E, _), R = E) ), R,
    [instantiation_error, no, no, no, no, no, no, no]).

/* Files that a source uses: modules, others, and files within it */
other(File) :-
    written(other, [':- module(other, [o1/0, o2/1, op(700, xfx, ~~>), o3//0]).',
    ':- meta_predicate o2(0).', ':- public o5/2.', 'o1.', 'o2(G) :- call(G).', 'o3 --> [].', 'o4.',
    'o5(_, _).'], File).
part(File) :- written(part, ['p1 :- p2.', 'p2 :- p3(1).'], File).
law(( other(_), member(Use, [':- use_module(other).', ':- use_module(other, [o1/0, o2/1 as oo]).',
     ':- use_module(other, except([o1/0])).', ':- reexport(other, [o1/0]).',
     ':- use_module(other, [o9/9]).', ':- ensure_loaded(other).', ':- autoload(other, [o2/1]).']),
     read_as([Use, 'a :- o2(b), oo(1), o1.', 'd :- x ~~> y.'], F), defined(F, L), called(F, L1),
     findall(Spec-Name, ( xref_uses_file(F, Spec, Path), file_base_name(Path, Name) ), Us),
     findall(P, ( xref_exported(F, G), indicated(G, P) ), Es) ), L-L1-Us-Es,
    [[a/0-local(2), d/0-local(3), o1/0-imported('other.pl'), o2/1-imported('other.pl'),
     o3/2-imported('other.pl'), (other:o1/0)-imported('other.pl'), (other:o2/1)-imported('other.pl'),
     (other:o3/2)-imported('other.pl'),
     (other:o5/2)-imported('other.pl')]-[2-a/0-b/0, 2-a/0-o1/0, 2-a/0-o2/1, 2-a/0-oo/1,
      3-d/0- ~~> / 2]-[other-'other.pl']-[],
     [a/0-local(2), o1/0-imported('other.pl'),
     oo/1-imported('other.pl')]-[2-a/0-o1/0, 2-a/0-o2/1, 2-a/0-oo/1]-[other-'other.pl']-[],
     [a/0-local(2), d/0-local(3), o2/1-imported('other.pl'),
     o3/2-imported('other.pl')]-[2-a/0-b/0, 2-a/0-o1/0, 2-a/0-o2/1, 2-a/0-oo/1,
     3-d/0- ~~> / 2]-[other-'other.pl']-[],
     [a/0-local(2), o1/0-imported('other.pl')]-[2-a/0-o1/0, 2-a/0-o2/1,
      2-a/0-oo/1]-[other-'other.pl']-[o1/0],
     [a/0-local(2)]-[1-directive(1)-o9/9, 2-a/0-o1/0, 2-a/0-o2/1, 2-a/0-oo/1]-[other-'other.pl']-[],
     [a/0-local(2), d/0-local(3), o1/0-imported('other.pl'), o2/1-imported('other.pl'),
     o3/2-imported('other.pl'), (other:o1/0)-imported('other.pl'), (other:o2/1)-imported('other.pl'),
     (other:o3/2)-imported('other.pl'),
     (other:o5/2)-imported('other.pl')]-[2-a/0-b/0, 2-a/0-o1/0, 2-a/0-o2/1, 2-a/0-oo/1,
      3-d/0- ~~> / 2]-[other-'other.pl']-[],
     [a/0-local(2), o2/1-imported('other.pl')]-[2-a/0-b/0, 2-a/0-o1/0, 2-a/0-o2/1,
      2-a/0-oo/1]-[other-'other.pl']-[]]).
law(( part(_), member(Os, [[silent(true)], [silent(true), process_include(false)]]), read_as(source,
     [':- include(part).', 'a :- p1.', ':- use_module(nothing_here).'], Os, F), defined(F, L),
     called(F, L1), findall(Spec-Name, ( xref_uses_file(F, Spec, Path), file_base_name(Path, Name) ),
     Us) ), L-L1-Us,
    [[a/0-local(2), p1/0-local('part.pl':1), p2/0-local('part.pl':2)]-[2-a/0-p1/0,
     ('part.pl':1)-p1/0-p2/0, ('part.pl':2)-p2/0-p3/1]-[part-'part.pl', nothing_here-'<not_found>'],
     [a/0-local(2)]-[2-a/0-p1/0]-[part-'part.pl', nothing_here-'<not_found>']]).
law(( other(O), read_as([a], F), xref_public_list(other, F,
     [module(M), exports(Es), public(Ps), meta(Ms), path(P)]), P == O, xref_public_list(O, P1, Es1, F),
     P1 == O, Es1 == Es, ( xref_public_list(F, F, [exports(_)]) -> R = yes ; R = no ) ), M-Es-Ps-Ms-R,
    [other-[o1/0, o2/1, op(700, xfx, ~~>), o3//0]-[o5/2]-[o2(0)]-no]).
law(( other(O), read_as([a], F), findall(R, ( member(Spec, [other, 'other.pl', library(lists),
     nothing_here, library(nothing_here), source]),
     ( xref_source_file(Spec, P, F, [silent(true)]) -> file_base_name(P, R0) ; R0 = no ), R = Spec-R0 ),
     L), ( xref_source_file(other, P2, O) -> true ; P2 = no ),
     ( P2 == O -> R1 = same ; R1 = P2 ) ), L-R1,
    [[other-'other.pl', 'other.pl'-'other.pl', library(lists)-'lists.pl', nothing_here-no,
     library(nothing_here)-no, source-'source.pl']-same]).

/* Comments that describe predicates */
law(( read_as([':- module(m, [a/2]).', '/** <module> The title', '', 'And more of it.', '*/', '',
     '%!  a(+X:integer, -Y) is det.', '%', '%   Does something. And more', '%   of it.', '%',
     '%   @arg X is a number', 'a(X, X).', '%!  b(?X, :G) is nondet.', '%!  b(+X, @Y, !Z) is semidet.',
     '%   Two ways', '%   to call it.', 'b(_, _). b(_, _, _).', '%% c(++X, --Y)', '%',
     '%  With two signs.', 'c(_, _).', '%!  d(+L)// is multi.', '%   A grammar.', 'd(_) --> [].',
     '% e(+X) is det.', 'e(_).', '%!  f is failure', 'f :- fail.'], F),
     findall(T, xref_comment(F, T, _), Ts),
     findall(P-S, ( xref_comment(F, H, S, _), indicated(H, P) ), Ss0), sort(Ss0, Ss),
     findall(M-D, xref_mode(F, M, D), Ms) ), Ts-Ss-Ms,
    [['The title']-[a/2-"Does something.", b/2-"Two ways to call it.", b/3-"Two ways to call it.",
     c/2-"With two signs.", d/3-"A grammar.", f/0-""]-[a(+integer, -any)-det, b(?(any), :(any))-nondet,
     b(+any, @(any), !(any))-semidet, c(++(any), --(any))-unknown, d(+any, ?(list), ?(list))-multi,
     f-failure]]).
law(( read_as(['%!  a(+X) is det.', '%   Text.', 'a(_).'], F), xref_comment(F, H, S, C),
     ( xref_comment(F, a(_), S1, _) -> true ; S1 = none ) ), H-S-C-S1,
    [(user:a(_))-"Text."-"%!  a(+X) is det.\n%   Text."-none]).

/* What the predicates of the system and of a program do with their arguments */
law(( member(G, [findall(_, g, _), forall(a, b), maplist(a, _), maplist(a, _, _), (a, b), (a -> b),
     \+ a, call(a, 1, 2), phrase(a, _), setof(Y, Y^p(Y), _), foo(a), atom_length(a, _), atom, 1, "text",
     m:g, thread_create(a, _, _), catch(a, _, b), clause(a, _)]),
     ( xref_meta(G, L) -> true ; L = none ) ), L,
    [[g], [a, b], [a+1], [a+2], [a, b], [a, b], [a], [a+2], [//(a)], [p(_)], none, none, none, none,
     none, none, [a], [a, b], [a]]).
law(( read_as([':- meta_predicate p1(0, ?, 1), p2(//, ^), p3(:, -).',
     'a :- p1(b, c, d), p2(e, f), p3(g, h).'], F), called(F, a/0, L), findall(C,
     ( member(G, [p1(x, y, z), p2(x, _^y), p3(x, y)]), ( xref_meta(F, G, C) -> true ; C = none ) ),
     Cs) ), L-Cs, [[b/0, d/1, e/2, f/0, p1/3, p2/2, p3/2]-[[x, z+1], [//(x), _^y], []]]).
:- multifile prolog:called_by/2, prolog:called_by/4, prolog:meta_goal/2, prolog:hook/1.
prolog:called_by(starts(G), [G, H+1]) :- H = ended.
prolog:called_by(starts(G, X), _, M, [G+2, H]) :- atom(X), atom_concat(in_, M, H).
prolog:meta_goal(surely(G), [G]).
prolog:hook(wakes(_)).
law(( read_as([':- module(m, []).',
     'a :- starts(b), starts(c, x), starts(d, _), surely(e), n:starting.'], F), called(F, a/0, L),
     read_as(['a :- starts(c, x).'], F1), called(F1, a/0, L1),
     ( xref_hook(wakes(_)) -> R = yes ; R = no ) ), L-L1-R,
    [[b/0, c/2, e/0, ended/1, in_m/0, starts/1, starts/2, surely/1,
     n:starting/0]-[c/2, in_user/0, starts/2]-yes]).
law(( findall(N/A, ( member(N/A, [atom_length/2, append/3, foo/1, findall/3, maplist/2, (',')/2,
     memberchk/2, format/2, assertion/1, dif/2]), functor(G, N, A), xref_built_in(G) ), L), findall(H,
     ( member(H, [term_expansion(_, _), user:portray(_), prolog:message(_, _, _), user:foo(_),
     portray(_), goal_expansion(_, _), user:message_hook(_, _, _), foo(_)]), \+ \+ xref_hook(H) ),
     Hs) ), L-Hs,
    [[atom_length/2, findall/3, (',')/2, memberchk/2, format/2]-[term_expansion(_, _), user:portray(_),
     prolog:message(_, _, _), goal_expansion(_, _), user:message_hook(_, _, _)]]).
law(( read_as(threads, [':- thread_local g/0.', 'g :- a.', 'a.'], [silent(true)], F),
     defined(F, L) ), L, [[a/0-local(3), g/0-local(2), g/0-(thread_local 1)]]).
law(( findall(R, ( member(D, [local(3), dynamic(4), multifile(f:5), thread_local(6), public(7),
     imported(f), dcg, foo(3), _]), ( xref_definition_line(D, L) -> R = L ; R = none ) ), Rs) ), Rs,
    [[3, 4, f:5, 6, 7, none, none, none, _]]).

/* Mistakes in a source: the rest of it is read. */
law(( read_as(['a :- b.', 'c :- d e.', 'f :- g.', 'h(', 'i.', 'j :- 3.', 'k :- X = Y, 4, X.', ':- 5.',
     ':- module.', 'l :- m.', ':- dynamic o/1.', ':- use_module(_).', ':- if.', '3.', '"text".', 'p.'],
     F), defined(F, L), called(F, L1) ), L-L1,
    [[a/0-local(1), f/0-local(3), j/0-local(6), k/0-local(7), l/0-local(10), o/1-(dynamic 11),
     p/0-local(16)]-[1-a/0-b/0, 3-f/0-g/0, 9-directive(9)-module/0, 10-l/0-m/0,
     13-directive(13)-if/0]]).

/* It is read again if it has changed, and forgotten on request. */
law(( read_as(['a :- b.'], F), xref_done(F, T), xref_source(F, [silent(true), comments(ignore)]),
     xref_done(F, T1), ( T == T1 -> R = same ; R = other ), defined(F, L),
     written(source, ['c :- d.'], F), set_time_file(F, [], [modified(12345)]),
     xref_source(F, [silent(true)]), defined(F, L1), xref_done(F, T2), xref_clean(F), defined(F, L2),
     findall(x, xref_current_source(F), Xs) ), R-L-L1-T2-L2-Xs,
    [same-[a/0-local(1)]-[c/0-local(1)]-12345.0-[]-[]]).
:- use_module(library(filesex), [set_time_file/3]).
law(( read_as(['a :- b.'], F), current_op(P, xfx, is), read_as([':- op(700, xfx, ===>).',
     ':- op(0, xfx, is).', 'a ===> b.', 'c(X) :- X ===> 2.'], F), current_op(P1, xfx, is),
     ( current_op(_, _, ===>) -> R = kept ; R = gone ), findall(O, xref_op(F, O), Os), defined(F, L),
     ( current_prolog_flag(xref, V) -> true ; V = none ) ), P-P1-R-Os-L-V,
    [700-700-gone-[op(700, xfx, ===>), op(0, xfx, is)]-[===> / 2-local(3), c/1-local(4)]-false]).

/* A stream instead of a file, and many clauses. */
law(( open_string("a :- b.\nc.\n", In), xref_source(some_name, [stream(In), silent(true)]),
     defined(some_name, L), called(some_name, L1), xref_clean(some_name) ), L-L1, []).
law(( numlist(1, 4000, Ns), maplist([N, L]>>format(atom(L),
     'p~d(X) :- p~d(X), q~d, findall(Y, r~d(Y), X).', [N, N, N, N]), Ns, Ls), read_as(Ls, F),
     aggregate_all(count, xref_defined(F, _, _), C), aggregate_all(count, xref_called(F, _, _), C1),
     findall(H, ( xref_called(F, r3999(_), H) ), Hs) ), C-C1-Hs, [4000-12000-[p3999(_)]]).

/* Arguments that a call adds come last; every way to load a file; a declaration that is made twice */
law(( read_as(['a :- call(maplist(b), [1]), call(findall(X), c(X), _).',
     'a :- call(foldl(d, [1]), 0, _), call(call(e, 1), 2).',
     'f :- maplist(maplist(g), [[1]]), once(call(h)), \\+ \\+ i, forall(member(X, [1]), ( j(X), k )).'],
     F), called(F, a/0, L), called(F, f/0, L1) ), L-L1,
    [[b/1, d/3, e/2, foldl/4, maplist/2]-[g/1, h/0, i/0, j/1, k/0, maplist/2, member/2]]).
law(( other(_), member(Use, [':- load_files(other, [if(changed)]).', ':- consult(other).',
     ':- [other].', ':- consult([other]).', ':- use_module([other, library(lists)]).',
     ':- reexport([other]).', ':- autoload(other).', ':- load_files([other], []).']),
     read_as([Use, 'a :- o1.'], F), findall(P, ( xref_defined(F, G, How), How \= local(_),
     indicated(G, P), P \= lists:_, functor(G, N, _), sub_atom(N, 0, 1, _, o) ), L0), sort(L0, L),
     findall(P, ( xref_exported(F, G), indicated(G, P) ), Es) ), L-Es,
    [[o1/0, o2/1, o3/2]-[], [o1/0, o2/1, o3/2]-[], [o1/0, o2/1, o3/2]-[], [o1/0, o2/1, o3/2]-[],
     [o1/0, o2/1, o3/2]-[], [o1/0, o2/1, o3/2]-[o1/0, o2/1, o3/2], [o1/0, o2/1, o3/2]-[],
     [o1/0, o2/1, o3/2]-[]]).
law(( read_as(['a(1).', ':- dynamic b/1.', 'a(2).', ':- dynamic b/1.', 'b(1).', 'a(3).', 'c :- a(1).',
     'c :- a(2), a(3).'], F), findall(P-How, ( xref_defined(F, G, How), indicated(G, P) ), L0),
     msort(L0, L), findall(P-By, ( xref_called(F, G, By), indicated(G, P) ), L1),
     findall(N, xref_called(F, a(_), _, _, N), L2) ), L-L1-L2,
    [[a/1-local(1), b/1-(dynamic 2), b/1-(dynamic 4), b/1-local(5), c/0-local(7)]-[a/1-c]-[7, 8]]).
law(( read_as(one, [':- module(one, [p1/0, p2/0, op(1, fx, p3)]).',
     ':- set_prolog_flag(double_quotes, atom).', '%! p1 is det.', '%  One.', 'p1 :- q1.'],
     [silent(true)], F1), read_as(two, [':- module(two, [r1/0, r2/1]).', '%! r1 is nondet.', '%  Two.',
     'r1 :- s1.'], [silent(true), comments(collect)], F2), findall([P, Es, Ds, Cs, Fs, Os, Ms, Ts, Us],
     ( member(F, [F1, F2]), xref_module(F, P), findall(G, xref_exported(F, G), Es),
     findall(G, xref_defined(F, G, _), Ds), findall(G, xref_called(F, G, _), Cs),
     findall(G, xref_prolog_flag(F, G, _, _), Fs), findall(G, xref_op(F, G), Os),
     findall(G, xref_mode(F, G, _), Ms), findall(G, xref_comment(F, _, G, _), Ts),
     findall(G, xref_uses_file(F, G, _), Us) ), L) ), L,
    [[[one, [p1, p2], [p1], [q1], [double_quotes], [op(1, fx, p3)], [p1], ["One."], []],
     [two, [r1, r2(_)], [r1], [s1], [], [], [r1], ["Two."], []]]]).
law(( read_as([':- module(three, [a/0, b/1, c//2, op(700, xfx, <=>)], []).', 'a :- b(x <=> y).'], F0),
     findall(P, ( xref_exported(F0, G), indicated(G, P) ), L0),
     read_as([':- module(three, [a/0, op(700, xfx, <=>)]).', ':- export((b/1, c//2)).',
     ':- export([d/0, op(200, xfx, **>)]).', ':- meta_predicate(b(0)).', ':- module_transparent d/0.',
     'a :- b(e), (x <=> y).'], F), findall(P, ( xref_exported(F, G), indicated(G, P) ), L),
     findall(O, xref_op(F, O), Os), called(F, L1) ), L0-L-Os-L1,
    [[a/0, b/1, c/4]-[a/0, b/1, c/4, d/0]-[op(700, xfx, <=>)]-[6-a/0- <=> / 2, 6-a/0-b/1, 6-a/0-e/0]]).

/* What listens to events gets more arguments, by the kind of event. */
law(( Es = [abort, erase, break, frame_finished, thread_exit, this_thread_exit, 'f/1', 'm:f/1'],
     maplist([E, S]>>atomic_list_concat(['prolog_listen(', E, ', b)'], S), Es, Ss),
     maplist([S, C]>>atomic_list_concat(['a :- ', S, '.'], C), Ss, Ls),
     maplist([S, C]>>( sub_atom(S, 0, _, 1, S1), atomic_list_concat(['a :- ', S1, ', []).'], C) ), Ss,
     Ls1), append(Ls, Ls1, Ls2), read_as(Ls2, F), called(F, L) ), L,
    [[1-a/0-b/0, 2-a/0-b/1, 3-a/0-b/3, 4-a/0-b/1, 5-a/0-b/1, 6-a/0-b/0, 7-a/0-b/2, 8-a/0-b/2, 9-a/0-b/0,
     10-a/0-b/1, 11-a/0-b/3, 12-a/0-b/1, 13-a/0-b/1, 14-a/0-b/0, 15-a/0-b/2, 16-a/0-b/2]]).
law(( read_as(source, [':- initialization(a).', ':- initialization(b, now).',
     ':- initialization(( c, d )).', 'e :- \\+ f, ( g -> h ; i ), !.'],
     [silent(true), register_called(all)], F), called(F, L) ), L,
    [[1-directive(1)-a/0, 1-directive(1)-(initialization)/1, 2-directive(2)-b/0,
     2-directive(2)-(initialization)/2, 3-directive(3)-c/0, 3-directive(3)-d/0,
     3-directive(3)-(initialization)/1, 4-e/0-!/0, 4-e/0-(->)/2, 4-e/0-(\+)/1, 4-e/0-f/0, 4-e/0-g/0,
     4-e/0-h/0, 4-e/0-i/0]]).

/* Comments with tags, blocks, and lines that go on */
law(( read_as(['%!  a(+X)', '%   With a tag.', '%   @arg X something', '%   @see b', 'a(_).',
     '/** b(+X) is det.', '', 'A block. With more.', '*/', 'b(_).', '/** c(-X:list(atom)) is semidet',
     ' *', ' * Stars before', ' * each line', ' */', 'c(_).', '%!  e(+X,', '%!    +Y) is',
     '%!    nondet.', '%', '%   In three lines', 'e(_, _).', '%!  m:f(+X) is det.', '%',
     '%   Elsewhere. ', '%!  no mode at all', '%', 'g.', '/* h(+X) is det. */', '%%%  i(+X) is det.',
     '%-  j(+X) is det.', '%!k(+X) is det.', 'z.', '%! z is det.', '% Not at the end.'], F),
     findall(P-S, ( xref_comment(F, H, S, _), indicated(H, P) ), Ss0), sort(Ss0, Ss),
     findall(M-D, xref_mode(F, M, D), Ms) ), Ss-Ms,
    [[(m:f/1)-"Elsewhere.", (user:a/1)-"With a tag.", (user:b/1)-"A block.",
     (user:c/1)-"Stars before each line.", (user:e/2)-"In three lines."]-[a(+any)-unknown, b(+any)-det,
     c(-list(atom))-semidet, e(+any, +any)-nondet, (m:f(+any))-det]]).

/* What is said while a source is read, if silent(true) does not forbid it */
:- dynamic said/2.
:- multifile user:message_hook/3.
user:message_hook(_, Kind, Lines) :-
    memberchk(Kind, [warning, error]), nb_current(listening, true),
    findall(T, ( member(L, Lines), said_as(L, T) ), Ts),
    atomic_list_concat(Ts, Text), assertz(said(Kind, Text)).
said_as(L, T) :- ( L = F-As -> format(string(T), F, As) ; atomic(L), L \== nl, T = L ).
:- nb_setval(listening, false).
said_by(Goal, L) :-
    retractall(said(_, _)), nb_setval(listening, true),
    ( catch(Goal, _, true) -> true ; true ), nb_setval(listening, false),
    findall(K-T, said(K, T), L).
law(( member(Os, [[silent(true)], [silent(false)], []]), said_by(read_as(source,
     [':- use_module(nothing_here).', ':- include(neither).', '%! a+b is det.', '%', '%  A sum.',
     'a :- use_module(nor_this).'], Os, _), L) ), L,
    [[], [warning-'file `nothing_here\' does not exist', warning-'file `neither\' does not exist',
     warning-'Invalid mode declaration in PlDoc comment: a+b is det'],
     [warning-'file `nothing_here\' does not exist', warning-'file `neither\' does not exist',
     warning-'Invalid mode declaration in PlDoc comment: a+b is det']]).

/* Goals in the arguments of many predicates of the system; imports that are not there; odd clauses */
law(( read_as(['a :- on_signal(int, _, b1), thread_create(b2, _), thread_create(b3, _, []).',
     'a :- thread_signal(main, b4), thread_at_exit(b5), when(ground(_), b6), freeze(_, b7).',
     'a :- call_with_depth_limit(b8, 9, _), call_with_inference_limit(b9, 9, _).',
     'a :- call_with_time_limit(1, b10), alarm(1, b11, _), alarm(1, b12, _, []), tnot(b13).',
     'a :- not_exists(b14), engine_create(_, b15, _), engine_create(_, b16, _, []).',
     'a :- profile(b17), with_output_to(string(_), b18), call_residue_vars(b19, _).',
     'a :- catch_with_backtrace(b20, _, b21), findnsols(1, _, b22, _).',
     'a :- findnsols(1, _, b23, _, []), setup_call_catcher_cleanup(b24, b25, _, b26).',
     'a :- at_halt(b27), snapshot(b28), transaction(b29), with_mutex(m, b30), notrace(b31).',
     'a :- call_cleanup(b32, b33), predsort(b34, [], _), assertion(b35), thread_idle(b36, long).',
     'a :- forall(b37, b38), limit(1, b39), distinct(_, b40), order_by([asc(_)], b41).',
     'a :- call_time(b42, _), not(b43), partition(b44, [], _, _), include(b45, [], _).',
     'a :- aggregate_all(count, b46, _).',
     'c --> call(d1), call(d2, 1), { d3 }, \\+ d4, ( d5 -> d6 ; d7 ), [e], "f", call(_), !, d8(1).',
     'c1 :- phrase(( call(d9), call(_), call(d10, 1) ), _, _).'], F), called(F, L0), findall(P,
     ( member(_-_-P, L0), P = N/_, sub_atom(N, 0, 1, _, C), memberchk(C, [b, d]) ), L1),
     sort(L1, L) ), L,
    [[b1/1, b10/0, b11/0, b12/0, b13/0, b14/0, b15/0, b16/0, b17/0, b18/0, b19/0, b2/0, b20/0, b21/0,
     b22/0, b23/0, b24/0, b25/0, b26/0, b27/0, b28/0, b29/0, b3/0, b30/0, b31/0, b32/0, b33/0, b34/3,
     b35/0, b36/0, b37/0, b38/0, b39/0, b4/0, b40/0, b41/0, b42/0, b43/0, b44/1, b45/1, b46/0, b5/0,
     b6/0, b7/0, b8/0, b9/0, d1/2, d10/3, d2/3, d3/0, d4/2, d5/2, d6/2, d7/2, d8/3, d9/2, distinct/2]]).
law(( other(_), read_as([':- use_module(other, [o9/9 as x, o8//1, o1/0, o7/7]).',
     ':- use_module(other, except([o1/0 as y])).', 'a :- x, y.'], F), called(F, L),
     defined(F, L1) ), L-L1,
    [[1-directive(1)-o7/7, 1-directive(1)-o8/3, 1-directive(1)-o9/9, 3-a/0-x/0,
     3-a/0-y/0]-[a/0-local(3), o1/0-imported('other.pl'), o2/1-imported('other.pl'),
     o3/2-imported('other.pl'), y/0-imported('other.pl')]]).
law(( read_as(['[a, b] :- c.', '[d].', 'e :- [f], [g, library(h)].', '3 :- j.', '"k" :- l.',
     '(m :- n) :- o.', 'p, q.', '(r ; s).', '{t}.', 'm : 3 :- u.', '[X|Y].', 'X --> a.', '3 --> a.',
     '(a1, [x]) --> c.', '- a.', 'm:(a2 :- b).', 'X.', '12.', '[].', '"abc".', 'end :- here.'], F),
     defined(F, L), called(F, L1) ), L-L1,
    [[(',')/2-local(7), (-)/1-local(15), (:-)/2-local(6), (;)/2-local(8), '[|]'/2-local(1),
     a1/2-local(14), d/0-local(2), e/0-local(3), end/0-local(21), {}/1-local(9),
     (m:a2/0)-local(16)]-[1-'[|]'/2-c/0, 6-(:-)/2-o/0, 14-a1/2-c/2, 16-(m:a2/0)-(m:b/0),
     21-end/0-here/0]]).

/* A comment hook receives source positions and the named variables
 * of the term that follows it. Cleaning the source removes both rows. */
:- multifile prolog:doc_compile_comment/6.
prolog:doc_compile_comment("%% widget", [1-[37,32|_]], _:Line, widget(V), ['X'=Arg],
                          [object(widget, label, Line), signature(widget, sig(x))]) :-
    Arg == V.
law(( read_as(['%% widget', 'widget(X).'], F),
      findall(K-S-C, xref_object_comment(F,K,S,C), Comments),
      findall(K-T, xref_object_signature(F,K,T), Signatures),
      xref_clean(F), \+ xref_object_comment(F,_,_,_), \+ xref_object_signature(F,_,_) ),
    Comments-Signatures, [[widget-label-1]-[widget-sig(x)]]).
law(( read_as([':- pce_autoload(w, library(widgets)).',
               'go(X) :- new(X, w(point(1,2))), new(_, w), new(_, extra).'], F),
      findall(K-How, xref_defined_class(F,K,How), Classes),
      findall(K, xref_used_class(F,K), Uses),
      xref_clean(F), \+ xref_used_class(F,_), \+ xref_defined_class(F,_,_) ),
    Classes-Uses, [[w-file(library(widgets))]-[w,point,extra]]).

:- initialization(( check_laws(cross_references), halt )).
