% Files that a program opens by the name of a resource.
:- use_module(laws).
:- use_module(library(readutil)).
:- use_module(library(filesex)).
:- discontiguous law/3.
:- multifile file_search_path/2, shop:resource/2, shop:resource/3.
:- dynamic place/1, file_search_path/2, shop:resource/2, shop:resource/3.

:- tmp_file(resources, D), make_directory(D), assertz(place(D)).
put(Name, Bytes) :-
    place(D), directory_file_path(D, Name, P),
    setup_call_cleanup(open(P, write, S, [type(binary)]), forall(member(B, Bytes), put_byte(S, B)), close(S)).
:- put('one.txt', `one\n`), put('two.txt', [0xc3, 0xa9, 0'\n]), put('mark.txt', [0xef, 0xbb, 0xbf, 0'x]).
% The files are in the second of these directories; there is no first.
file_search_path(goods, Place) :- place(D), member(N, [none, '.']), directory_file_path(D, N, Place).

shop:resource(one, goods('one.txt')).
shop:resource(two, goods('two.txt')).
shop:resource(two, goods('one.txt')).
shop:resource(text/N, goods(File)) :- member(N, [one, two]), file_name_extension(N, txt, File).
shop:resource("three", goods('one.txt')).
shop:resource(missing, goods('missing.txt')).
shop:resource(mark, goods('mark.txt')).
shop:resource(five, data, goods('two.txt')).
resource(everywhere, goods('one.txt')).

text(Name, Text) :- text(Name, [], Text).
text(Name, Options, Text) :-
    setup_call_cleanup(open_resource(Name, S, Options), read_stream_to_codes(S, Text), close(S)).
file(Name, File) :- current_resource(Name, goods(File)).

law(text(shop:one, T), T, [`one\n`]).
law(text(shop:two, T), T, [[0xe9, 0'\n]]).
law(text(shop:two, [type(binary)], T), T, [[0xc3, 0xa9, 0'\n]]).
law(text(shop:two, [encoding(iso_latin_1)], T), T, [[0xc3, 0xa9, 0'\n]]).
law(text(shop:mark, T), T, [`x`]).
law(text(shop:mark, [bom(false)], T), T, [[0xfeff, 0'x]]).
law(text(shop:(text/two), T), T, [[0xe9, 0'\n]]).
law(text(shop:"three", T), T, [`one\n`]).
law(text(shop:five, T), T, [[0xe9, 0'\n]]).
law((open_resource(shop:one, S), stream_property(S, file_name(F)), close(S), file_base_name(F, B)), B, ['one.txt']).
% What user has is there for every module.
law((member(M, [user, shop, nosuch_module]), text(M:everywhere, T)), M-T,
    [user-`one\n`, shop-`one\n`, nosuch_module-`one\n`]).
law(text(everywhere, T), T, [`one\n`]).
% The second argument was once a class.
law((open_resource(shop:one, class, S), read_stream_to_codes(S, T), close(S)), T, [`one\n`]).

law(open_resource(shop:none, _), x, raises(existence_error(resource, shop:none))).
law(open_resource(shop:three, _), x, raises(existence_error(resource, shop:three))).
law(open_resource(user:one, _), x, raises(existence_error(resource, user:one))).
law(open_resource(shop:12, _), x, raises(type_error(string, 12))).
law((absolute_file_name(goods('missing.txt'), F), catch(open_resource(shop:missing, _), error(E, _), true)), Same,
    [true]) :- Same = true, E = existence_error(source_sink, F).
law(open_resource(shop:one, s), x, raises(uninstantiation_error(s))).
law(open_resource(shop:one, _, [type(x)]), x, raises(domain_error(stream_option, type(x)))).

law(file(shop:two, F), F, ['two.txt', 'one.txt']).
law(file(shop:(text/N), F), N-F, [one-'one.txt', two-'two.txt']).
law(file(shop:five, F), F, ['two.txt']).
law(file(shop:everywhere, _), x, []).
law(file(N, F), N-F, [everywhere-'one.txt']).
law(file(system:_, _), x, []).
law((file(unknown_module:one, _) ; current_module(unknown_module)), x, []).
law(file(M:five, _), M, [shop]).

:- initialization(( check_laws(resources), place(D), delete_directory_and_contents(D), halt )).
