:- use_module(laws).
:- use_module(library(uri)).
:- discontiguous law/3.

/* Resource identifiers: their parts, normal forms, escapes, references and edits. */

/* Parts. A part that is not there is unbound, one that is empty is ''. */
law(uri_components('http://u@h:80/a/b?q=1&r#f', Parts), Parts,
    [uri_components(http, 'u@h:80', '/a/b', 'q=1&r', f)]).
law(uri_components('', Parts), Parts, [uri_components(_, _, '', _, _)]).
law(uri_components('a/b', Parts), Parts, [uri_components(_, _, 'a/b', _, _)]).
law(uri_components('//h', Parts), Parts, [uri_components(_, h, '', _, _)]).
law(uri_components('http:', Parts), Parts, [uri_components(http, _, '', _, _)]).
law(uri_components('http://h?#', Parts), Parts, [uri_components(http, h, '', '', '')]).
law(uri_components(':a:b', Parts), Parts, [uri_components(_, _, ':a:b', _, _)]).
law(uri_components('a/b:c', Parts), Parts, [uri_components(_, _, 'a/b:c', _, _)]).
law(uri_components("a b:\u00e9?c?d#e#f", Parts), Parts, [uri_components('a b', _, '\u00e9', 'c?d', 'e#f')]).
law(uri_components(`http://h`, Parts), Parts, [uri_components(http, h, '', _, _)]).
law(uri_components('urn:isbn:0451:a?b#c', Parts), Parts, [urn_components(urn, isbn, '0451:a', b, c)]).
law(uri_components('urn:isbn', Parts), Parts, [urn_components(urn, _, isbn, _, _)]).
law(uri_components('urn://h/a:b', Parts), Parts, [urn_components(urn, _, '//h/a:b', _, _)]).
law(uri_components('URN:a:b', Parts), Parts, [uri_components('URN', _, 'a:b', _, _)]).

/* The other way nothing is escaped, and an empty query is no query. */
law(uri_components(URI, uri_components(http, h, '/a b', 'c d', 'e f')), URI, ['http://h/a b?c d#e f']).
law(uri_components(URI, uri_components(_, "h", "/p", _, _)), URI, ['//h/p']).
law(uri_components(URI, uri_components(http, h, '', '', '')), URI, ['http://h#']).
law(uri_components(URI, uri_components(_, _, _, _, _)), URI, ['']).
law(uri_components(URI, urn_components(urn, a, b, _, c)), URI, ['urn:a:b#c']).
law(uri_components(URI, urn_components(urn, _, b, _, _)), URI, ['urn:b']).
law(uri_components(_, _), true, raises(instantiation_error)).
law(uri_components(_, foo), true, raises(instantiation_error)).
law(uri_components(_, uri_components(http, 1, _, _, _)), true, raises(type_error(string, 1))).
law(uri_components(f(x), _), true, raises(type_error(string, f(x)))).
law(uri_components([a, 1], _), true, raises(type_error(character, 1))).
law(uri_components([a|_], _), true, raises(instantiation_error)).

/* A scheme of one letter is taken for the drive of a file name. */
law(uri_is_global('http:a'), true, [true]).
law(uri_is_global('a+b.c-1:'), true, [true]).
law(uri_is_global('c:/a'), true, []).
law(uri_is_global('a_b:c'), true, []).
law(uri_is_global('a/b:c'), true, []).
law(uri_is_global(_), true, raises(instantiation_error)).

/* Fields. */
law(uri_data(Field, uri_components(a, b, c, d, e), Value), Field-Value,
    [scheme-a, authority-b, path-c, search-d, fragment-e]).
law(uri_data(Field, urn_components(a, b, c, d, e), Value), Field-Value,
    [scheme-a, nid-b, nss-c, search-d, fragment-e]).
law(uri_data(path, uri_components(a, b, c, d, e), f, New), New, [uri_components(a, b, f, d, e)]).
law(uri_data(search, urn_components(a, b, c, d, e), f, New), New, [urn_components(a, b, c, f, e)]).
law(uri_data(foo, uri_components(a, b, c, d, e), _), true, []).
law(uri_data(foo, uri_components(a, b, c, d, e), f, _), true, raises(domain_error(uri_field, foo))).
law(uri_data(path, _, f, _), true, raises(instantiation_error)).
law(uri_authority_data(Field, uri_authority(a, b, c, d), Value), Field-Value,
    [user-a, password-b, host-c, port-d]).

/* An authority. */
law(uri_authority_components('u:p@h:80', Parts), Parts, [uri_authority(u, p, h, 80)]).
law(uri_authority_components('h', Parts), Parts, [uri_authority(_, _, h, _)]).
law(uri_authority_components('u%40x:p%3Aq@h%41:80', Parts), Parts, [uri_authority('u@x', 'p:q', 'hA', 80)]).
law(uri_authority_components('[::1]:80', Parts), Parts, [uri_authority(_, _, '::1', 80)]).
law(uri_authority_components('a:b:c@d@e:http', Parts), Parts, [uri_authority(a, 'b:c', 'd@e', http)]).
law(uri_authority_components('h:', Parts), Parts, [uri_authority(_, _, h, 0)]).
law(uri_authority_components('h:080', Parts), Parts, [uri_authority(_, _, h, 80)]).
law(uri_authority_components('h:8x', Parts), Parts, [uri_authority(_, _, h, '8x')]).
law(uri_authority_components(Text, uri_authority(u, p, h, 80)), Text, ['u:p@h:80']).
law(uri_authority_components(Text, uri_authority(_, p, h, _)), Text, [h]).
law(uri_authority_components(Text, uri_authority(_, _, '::1', '80')), Text, ['[::1]:80']).
law(uri_authority_components(_, uri_authority(_, _, h, 1.5)), true, raises(type_error(string, 1.5))).

/* A query. A + is a blank in a value only, and & and ; both end a value. */
law(uri_query_components('a=b&c+d=e+f;g%26=%3d%C3%A9', List), List, [[a=b, 'c+d'='e f', 'g&'='=\u00e9']]).
law(uri_query_components('a=b=c&=&d=', List), List, [[a='b=c', ''='', d='']]).
law(uri_query_components('a=b&&c=d&', List), List, [[a=b, '&c'=d]]).
law(uri_query_components('', List), List, [[]]).
law(uri_query_components('a=b&c', _), true, raises(syntax_error(illegal_uri_query))).
law(uri_query_components(Query, [a='b&c=d e+f;\u00e9', b-1, c(2.5), "d"="x/y?z"]), Query,
    ['a=b%26c%3Dd%20e%2Bf%3B%C3%A9&b=1&c=2.5&d=x/y?z']).
law(uri_query_components(Query, []), Query, ['']).
law(uri_query_components(_, [a=b, c]), true, raises(type_error(name_value, c))).
law(uri_query_components(_, [a=_]), true, raises(instantiation_error)).
law(uri_query_components(_, [a=f(x)]), true, raises(type_error(string, f(x)))).
law(( length(List, 20000), maplist(=(a=b), List), uri_query_components(Query, List),
      uri_query_components(Query, List1), List1 == List ), true, [true]).

/* Escapes. */
law(( member(Part, [query_value, fragment, path, segment]), uri_encoded(Part, 'a&b=c/d?e+f:g@h i;', Text) ),
    Part-Text,
    [ query_value-'a%26b%3Dc/d?e%2Bf%3Ag@h%20i%3B', fragment-'a&b=c/d?e+f:g@h%20i;',
      path-'a&b=c/d%3Fe+f%3Ag@h%20i;', segment-'a&b=c%2Fd%3Fe+f%3Ag@h%20i;' ]).
law(uri_encoded(path, '\u00e9\u20ac\U0001F600', Text), Text, ['%C3%A9%E2%82%AC%F0%9F%98%80']).
law(uri_encoded(path, 12, Text), Text, ['12']).
law(( member(Part, [query_value, path]), uri_encoded(Part, Value, 'a+b%20%2B%c3%a9') ), Part-Value,
    [query_value-'a b +\u00e9', path-'a+b +\u00e9']).
/* What is no UTF-8 stands for itself, and so does a % without two digits. */
law(uri_encoded(path, Value, '%e9%C3%28%zz%4'), Value, ['\u00e9\u00c3(%zz%4']).
law(( uri_encoded(path, Value, '%c0%80%ed%a0%80'), atom_codes(Value, Codes) ), Codes,
    [[0xc0, 0x80, 0xed, 0xa0, 0x80]]).
law(uri_encoded(path, 'a b', 'a b'), true, []).
law(uri_encoded(foo, a, _), true, raises(domain_error(uri_component, foo))).
law(uri_encoded("path", a, _), true, raises(type_error(atom, "path"))).
law(uri_encoded(path, _, _), true, raises(instantiation_error)).
law(uri_encoded(path, [a], _), true, raises(type_error(string, [a]))).

/* Normal forms. */
law(uri_normalized('HTTP://U@Www.Example.ORG:80/%7efoo/./b/../%C3%a9?A+b=c d#x+y', Normal), Normal,
    ['http://u@www.example.org:80/~foo/%C3%A9?A%2Bb=c%20d#x%20y']).
law(iri_normalized('HTTP://H/%7e\u00e9/%c3%a9 x', Normal), Normal, ['http://h/%7e\u00e9/%c3%a9%20x']).
law(uri_normalized_iri('HTTP://H/%7e\u00e9/%c3%a9 x%zz', Normal), Normal, ['http://h/~\u00e9/\u00e9%20x%zz']).
/* A delimiter that is escaped stays so. */
law(uri_normalized('http://h/a%2fb%40?c%26d%3De#f%3f', Normal), Normal, ['http://h/a%2Fb%40?c%26d%3De#f%3F']).
law(uri_normalized('http://h/a/%2E%2e/b', Normal), Normal, ['http://h/b']).
law(uri_normalized('../a', Normal), Normal, ['/a']).
law(uri_normalized('a/..//b', Normal), Normal, ['/.//b']).
law(uri_normalized('urn:NID:A/../b', Normal), Normal, ['urn:nid:a%2F..%2Fb']).
law(uri_normalized('../X%41', 'http://H/a/b?c', Normal), Normal, ['http://h/XA']).
law(iri_normalized('../X%41', 'http://H/a/b?c', Normal), Normal, ['http://h/X%41']).
law(uri_normalized_iri('../%c3%a9', 'http://H/a/b?c', Normal), Normal, ['http://h/\u00e9']).
law(uri_iri('http://%C3%A9.org/%C3%BC%20x', IRI), IRI, ['http://\u00e9.org/\u00fc%20x']).
law(uri_iri(URI, 'http://\u00e9.org/\u00fc x'), URI, ['http://%C3%A9.org/%C3%BC%20x']).
law(uri_iri(_, _), true, raises(instantiation_error)).

/* References: the examples of RFC 3986, 5.4. */
law(( member(Reference, [ 'g:h', g, './g', 'g/', '/g', '//g', '?y', 'g?y', '#s', 'g#s', 'g?y#s', ';x', 'g;x',
                          'g;x?y#s', '', '.', './', '..', '../', '../g', '../..', '../../', '../../g' ]),
      uri_resolve(Reference, 'http://a/b/c/d;p?q', URI) ), URI,
    [ 'g:h', 'http://a/b/c/g', 'http://a/b/c/g', 'http://a/b/c/g/', 'http://a/g', 'http://g',
      'http://a/b/c/d;p?y', 'http://a/b/c/g?y', 'http://a/b/c/d;p?q#s', 'http://a/b/c/g#s',
      'http://a/b/c/g?y#s', 'http://a/b/c/;x', 'http://a/b/c/g;x', 'http://a/b/c/g;x?y#s',
      'http://a/b/c/d;p?q', 'http://a/b/c/', 'http://a/b/c/', 'http://a/b/', 'http://a/b/',
      'http://a/b/g', 'http://a/', 'http://a/', 'http://a/g' ]).
law(( member(Reference, [ '../../../g', '/./g', '/../g', 'g.', '.g', 'g..', '..g', './../g', './g/.', 'g/./h',
                          'g/../h', 'g;x=1/./y', 'g;x=1/../y', 'g?y/./x', 'g#s/../x', 'http:g' ]),
      uri_resolve(Reference, 'http://a/b/c/d;p?q', URI) ), URI,
    [ 'http://a/g', 'http://a/g', 'http://a/g', 'http://a/b/c/g.', 'http://a/b/c/.g', 'http://a/b/c/g..',
      'http://a/b/c/..g', 'http://a/b/g', 'http://a/b/c/g/', 'http://a/b/c/g/h', 'http://a/b/c/h',
      'http://a/b/c/g;x=1/y', 'http://a/b/c/y', 'http://a/b/c/g?y/./x', 'http://a/b/c/g#s/../x', 'http:g' ]).
law(uri_resolve(a, 'http://h', URI), URI, ['http://h/a']).
law(uri_resolve(a, 'b/c', URI), URI, ['b/a']).
law(uri_resolve('http://h/a', _, URI), URI, ['http://h/a']).
law(uri_resolve(a, _, _), true, raises(instantiation_error)).
law(( numlist(1, 20000, List), atomic_list_concat(List, '/../', Path), uri_resolve(Path, 'http://h/a/b', URI) ), URI,
    ['http://h/a/20000']).

/* Edits. */
law(( member(Edit, [ scheme(https), user(u), [user(u), password(p)], host('::1'), port(80), port(_), path(x),
                     path('/x y'), path('../x'), search([x=y, b=1]), fragment(_), [] ]),
      uri_edit(Edit, 'http://h:1/a/b?b=c&d=e#f', URI) ), URI,
    [ 'https://h:1/a/b?b=c&d=e#f', 'http://u@h:1/a/b?b=c&d=e#f', 'http://u:p@h:1/a/b?b=c&d=e#f',
      'http://[::1]:1/a/b?b=c&d=e#f', 'http://h:80/a/b?b=c&d=e#f', 'http://h/a/b?b=c&d=e#f',
      'http://h:1/a/x?b=c&d=e#f', 'http://h:1/x%20y?b=c&d=e#f', 'http://h:1/x?b=c&d=e#f',
      'http://h:1/a/b?d=e&x=y&b=1#f', 'http://h:1/a/b?b=c&d=e', 'http://h:1/a/b?b=c&d=e#f' ]).
law(uri_edit([scheme(https), host(h), path(a)], '', URI), URI, ['https://h/a']).
law(uri_edit(fragment(x), 'urn:a:b', URI), URI, ['urn:a:b#x']).
law(uri_edit(foo(x), 'http://h', _), true, raises(domain_error(uri_edit, foo(x)))).
law(uri_edit(search(x), 'http://h?a=b', _), true, raises(type_error(list, x))).
law(uri_edit(search([a=b]), 'http://h?a', _), true, raises(syntax_error(illegal_uri_query))).

/* File names. */
law(uri_file_name(URI, '/a b/c?d%'), URI, ['file:///a%20b/c%3Fd%25']).
law(uri_file_name('file:///a%20b/%C3%A9', File), File, ['/a b/\u00e9']).
law(uri_file_name('file://localhost/a', File), File, ['/a']).
law(uri_file_name('file://some.other.host/a', _), true, []).
law(uri_file_name('http://h/a', _), true, []).
law(( absolute_file_name(a, File), uri_file_name(URI, a), uri_file_name(URI, File1), File1 == File ),
    true, [true]).
law(uri_file_name(_, _), true, []).

:- initialization(( check_laws(uris), halt )).
