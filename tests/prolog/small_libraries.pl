:- use_module(laws).
:- use_module(library(files)).
:- use_module(library(iostream)).
:- use_module(library(lazy_lists)).
:- use_module(library(lists)).
:- use_module(library(random_terms)).
:- use_module(library(tables)).
:- use_module(library(unicode/blocks)).
:- use_module(library(unicode/unicode_data)).
:- use_module(library(varnumbers)).
:- use_module(library(backcomp)).
:- discontiguous law/3.

/* Libraries of a few predicates each. */

:- dynamic folder/1.
:- multifile user:file_search_path/2, iostream:open_hook/6.
user:file_search_path(unicode, Folder) :- small_libraries_folder(Folder).
small_libraries_folder(Folder) :- user:folder(Folder).
prepare :-
    tmp_file(small_libraries, Folder), make_directory(Folder), assertz(folder(Folder)),
    write_file('a.txt', "one\ntwo\n"),
    write_file('UnicodeData.txt',
        "0041;LATIN CAPITAL LETTER A;Lu;0;L;;;;;N;;;;0061;\n0037;DIGIT SEVEN;Nd;0;EN;;7;7;7;N;;;;;\n01C5;LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON;Lt;0;L;<compat> 0044 017E;;;;N;LATIN LETTER CAPITAL D SMALL Z HACEK;;01C4;01C6;01C5\n").
write_file(Name, Text) :-
    in_folder(Name, File), setup_call_cleanup(open(File, write, S), write(S, Text), close(S)).
in_folder(Name, File) :- folder(Folder), atomic_list_concat([Folder, /, Name], File).
clean_up :-
    forall(member(N, ['a.txt', 'b.txt', 'UnicodeData.txt']), ( in_folder(N, F), ( exists_file(F) -> delete_file(F) ; true ) )),
    folder(Folder), delete_directory(Folder).

% files
law(( in_folder('a.txt', F), findall(M, ( member(M, [read, write, append]), can_open_file(F, M) ), Ms) ), Ms,
    [[read, write]]).
law(( in_folder('new.txt', F), findall(M, ( member(M, [read, write]), can_open_file(F, M) ), Ms) ), Ms, [[write]]).
law(( working_directory(Old, Old), folder(D), chdir(D), exists_file('a.txt'), chdir(Old),
     working_directory(Now, Now), Now == Old ), ok, [ok]).

% iostream
contents(Name, Options, Text-Kept) :-
    open_any(Name, read, In, Close, Options), read_string(In, _, Text), close_any(Close),
    ( is_stream(In) -> Kept = open ; Kept = closed ).
law(( in_folder('a.txt', F), contents(F, [], A), contents(file(F), [], B), contents(string("abc"), [], C) ),
    [A, B, C], [["one\ntwo\n"-closed, "one\ntwo\n"-closed, "abc"-closed]]).
law(( in_folder('a.txt', F), open(F, read, S), contents(S, [], A), contents(stream(S), [], B), close(S) ), A-B,
    [("one\ntwo\n"-open)-(""-open)]).
law(( in_folder('b.txt', F), open_any(F, write, S, Close, []), write(S, done), close_any(Close), contents(F, [], A) ), A,
    ["done"-closed]).
law(( in_folder('a.txt', F), open(F, read, S, [encoding(utf8)]), open_any(S, read, S1, Close, [encoding(octet)]),
     stream_property(S1, encoding(E1)), close_any(Close), stream_property(S, encoding(E2)), close(S) ), E1-E2,
    [octet-utf8]).
iostream:open_hook(twice(Text), read, Stream, close(Stream), Options, Options) :-
    string_concat(Text, Text, All), open_string(All, Stream).
law(contents(twice("ab"), [], T), T, ["abab"-closed]).
law(contents(nothing(1), [], T), T, raises(existence_error(source_sink, nothing(1)))).
law(contents(_, [], T), T, raises(instantiation_error)).
law(close_any(writeln(x)), ok, []).

% lazy_lists
law(( message_queue_create(Q), forall(member(X, [a,b,c]), thread_send_message(Q, X)),
     lazy_list(lazy_message_queue(Q, [timeout(0)]), L), L = [A,B|_], length(L, N) ), [A,B,N], [[a,b,3]]).
law(( message_queue_create(Q), forall(member(X, [a,b,c]), thread_send_message(Q, X)),
     lazy_message_queue(Q, [chunk(2),timeout(0)], L, T), T = [], lazy_message_queue(Q, [chunk(2),timeout(0)], M, U) ),
    L-M-U, [[a,b]-[c]-[]]).

% random_terms
made(Options, Count, T) :- between(1, Count, _), random_term(T, Options).
law(forall(made([depth(0)], 50, T), \+ compound(T)), ok, [ok]).
law(( findall(T, made([w_cycle(0),w_share(0),w_copy(0),w_var(0),max_arity(2),functors([f]),atoms([a]),w_int(0),
                       w_float(0),w_rational(0),w_string(0)], 100, T), Ts),
     forall(member(T, Ts), shape(T)), memberchk(f(_,_), Ts), memberchk(a, Ts) ), ok, [ok]).
shape(a).
shape(f()).
shape(f(X)) :- shape(X).
shape(f(X,Y)) :- shape(X), shape(Y).
law(once(( made([], 500, T), cyclic_term(T) )), ok, [ok]).
law(( findall(T, made(_{depth:0,max_int:2,w_int:100,w_atom:0,w_var:0,w_float:0,w_rational:0,w_string:0}, 200, T), Ts),
     sort(Ts, Set) ), Set, [[-2,-1,0,1,2]]).

% unicode
law(( unicode_block(Name, 0x370, End) ), Name-End, ['Greek and Coptic'-0x3ff]).
law(( aggregate_all(count, unicode_block(_, _, _), N), N > 300 ), ok, [ok]).
law(findall(P, unicode_property(0'A, P), Ps), Ps,
    [[name('latin capital letter a'), general_category('Lu'), canonical_combining_class(0), bidi_class(l),
      bidi_mirrored(n), simple_lowercase_mapping(0'a)]]).
law(findall(P, unicode_property(0x1c5, P), Ps), Ps,
    [[name('latin capital letter d with small letter z with caron'), general_category('Lt'),
      canonical_combining_class(0), bidi_class(l), decomposition_type('<compat> 0044 017E'), bidi_mirrored(n),
      unicode_1_name('latin letter capital d small z hacek'), simple_uppercase_mapping(0x1c4),
      simple_lowercase_mapping(0x1c6), simple_titlecase_mapping(0x1c5)]]).
law(( unicode_property(C, numeric_type_1(7)) ), C, [0'7]).

% Names of older versions
law(( T = f(X,_,X), numbervars(T), format(atom(A), '~p', [T]) ), A, ['f(A,B,A)']).
law(( set_pil_on, set_pil_off ), ok, [ok]).
law(( mutex_create(M), current_mutex(M, O1, C1), mutex_lock(M), current_mutex(M, O2, C2), mutex_unlock(M) ),
    [O1,C1,O2,C2], [[[],0,main,1]]).
law(current_mutex(no_such_mutex, _, _), ok, []).
law(( current_thread(main, S), \+ current_thread(no_such_thread, _) ), S, [running]).
law(( message_queue_create(Q), thread_send_message(Q, a), message_queue_size(Q, N) ), N, [1]).
:- dynamic ended/1.
law(( thread_create(( thread_at_exit(assertz(ended(1))), thread_at_exit(assertz(ended(2))) ), T, []), thread_join(T),
     findall(X, retract(ended(X)), Xs) ), Xs, [[2,1]]).
mine(1).
law(( lock_predicate(mine, 1), built_in(A), unlock_predicate(mine, 1), built_in(B), mine(X) ), [A,B,X], [[yes,no,1]]).
built_in(Is) :- ( predicate_property(mine(_), built_in) -> Is = yes ; Is = no ).
law(( '$declare_module'(declared_here, 'some/file.pl', 3), module_property(declared_here, file(F)),
     module_property(declared_here, line_count(L)) ), F-L, ['some/file.pl'-3]).

% A chunk can have any size.
:- use_module(library(solution_sequences)).
law(findnsols(1000000000000, X, member(X, [1,2]), L), L, [[1,2]]).
law(( findnsols(70000, X, between(1, 140001, X), L), length(L, N), L = [First|_], last(L, Last) ),
    N-First-Last, [70000-1-70000, 70000-70001-140000, 1-140001-140001]).
law(( findnsols(131070, X, between(1, 131070, X), L), length(L, N), nth1(65536, L, Y), last(L, Last) ),
    N-Y-Last, [131070-65536-131070]).
law(findnsols(3, X, between(1, 7, X), [A,B|T]), [A,B|T], [[1,2,3], [4,5,6]]).

:- initialization(( prepare, call_cleanup(check_laws(small_libraries), clean_up), halt )).
