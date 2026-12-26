:- use_module(laws).
:- use_module(library(url)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Addresses of the web with the older library for them. */

/* The parts of an address. */
law(( member(X, ['http://www.xyz.org/hello?msg=Hello+World%21#x', 'http://a.org', 'HTTP://A.org/B',
     'https://a.org:443/b', 'ftp://u:p@a.org/b/c', 'file:///tmp/x', 'file://h/x', 'mailto:me@a.org',
     'foo:bar', 'urn:isbn:123', 'svn+ssh://a/b', "http://a.org/b", 'http:', 'http://', 'http:///a']),
     parse_url(X, P) ), P,
    [[protocol(http), host('www.xyz.org'), path('/hello'), search([msg='Hello World!']), fragment(x)],
     [protocol(http), host('a.org'), path(/)], [protocol(http), host('A.org'), path('/B')],
     [protocol(https), host('a.org'), port(443), path('/b')],
     [protocol(ftp), user('u:p'), host('a.org'), path('/b/c')], [protocol(file), path('/tmp/x')],
     [protocol(file), path('h/x')], [protocol(mailto), path('me@a.org')], [protocol(foo), path(bar)],
     [protocol(urn), path('isbn:123')], [protocol('svn+ssh'), host(a), path('/b')],
     [protocol(http), host('a.org'), path('/b')], [protocol(http), path(/)],
     [protocol(http), host(''), path(/)], [protocol(http), host(''), path('/a')]]).
law(( member(X, ['a.org/b', 'www.a.org', '/a/b', '', ':80/', 'u@h/x', 'h:80/x', '//a.org/b']),
     parse_url(X, P) ), P,
    [[protocol(http), host('a.org'), path('/b')], [protocol(http), host('www.a.org'), path(/)],
     [protocol(http), host(''), path('/a/b')], [protocol(http), host(''), path(/)],
     [protocol(http), host(''), port(80), path(/)], [protocol(http), user(u), host(h), path('/x')],
     [protocol(h), path('80/x')], [protocol(http), host(''), path('//a.org/b')]]).
law(( member(X, ['http://a.org?q=1', 'http://a.org#f', 'http://a.org/?', 'http://a.org/#',
     'http://a.org/a?b', 'http://a.org/a?b=', 'http://a.org/a?=b', 'http://a.org/a?b=1&c=2;d',
     'http://a.org/a?b=1&&c', 'http://a.org/a?b+c=1+2', 'http://a.org/a?b=1=2', 'http://a.org/a?x[]=1',
     'http://a.org/a#b?c']), parse_url(X, P) ), P,
    [[protocol(http), host('a.org'), path(/), search([q='1'])],
     [protocol(http), host('a.org'), path(/), fragment(f)],
     [protocol(http), host('a.org'), path(/), search([''])],
     [protocol(http), host('a.org'), path(/), fragment('')],
     [protocol(http), host('a.org'), path('/a'), search([b])],
     [protocol(http), host('a.org'), path('/a'), search([b=''])],
     [protocol(http), host('a.org'), path('/a'), search([''=b])], [protocol(http), host('a.org'),
     path('/a'), search([b='1', c='2', d])], [protocol(http), host('a.org'), path('/a'),
     search([b='1', '', c])], [protocol(http), host('a.org'), path('/a'), search(['b c'='1 2'])],
     [protocol(http), host('a.org'), path('/a'), search([b='1=2'])],
     [protocol(http), host('a.org'), path('/a'), search(['x[]'='1'])],
     [protocol(http), host('a.org'), path('/a'), fragment('b?c')]]).
law(( member(X, ['http://h/%41%2f', 'http://h/%C3%A9', 'http://h/%E9', 'http://h/%C3%A9%E9',
     'http://h/a+b', 'http://a%41b/x', 'http://u%40@h/x', 'http://h/a?%26=%3d',
     'http://h/a?k=%0D%0Ax%0Ay', 'http://h/a#%41+b']), parse_url(X, P) ), P,
    [[protocol(http), host(h), path('/A/')], [protocol(http), host(h), path('/é')],
     [protocol(http), host(h), path('/é')], [protocol(http), host(h), path('/éé')],
     [protocol(http), host(h), path('/a b')], [protocol(http), host(aAb), path('/x')],
     [protocol(http), user('u@'), host(h), path('/x')],
     [protocol(http), host(h), path('/a'), search([& = (=)])],
     [protocol(http), host(h), path('/a'), search([k='\nx\ny'])],
     [protocol(http), host(h), path('/a'), fragment('A b')]]).
law(( member(X, ['?q=1', '#f', 'a?q', 'a#f', 'http://a.org:/', 'http://a.org:x/', 'http://a@b@c/',
     'http://a.org/a b', 'http://a.org/%zz', 'http://a.org/%4', 'http://a.org/\u00e9',
     'http://a.org/{a}', 'http://[::1]/', 'http://a.org/a#b#c', 'C:\\x', '1a:b', 'http://a.org/a\nb']),
     ( parse_url(X, _) -> R = yes ; R = no ) ), R,
    [no, no, no, no, no, no, no, no, no, no, no, no, no, no, no, no, no]).
law(( member(X, [`http://a.org`, f(x), []]), catch(parse_url(X, _), error(E, _), true) ), E,
    [type_error(atom, [104, 116, 116, 112, 58, 47, 47, 97, 46, 111, 114, 103]), type_error(atom, f(x)),
     type_error(atom, [])]).
law(( member(P, [[protocol(http), host('a.org'), path(/)], [host(_), protocol(_), path(_)],
     [protocol(_)|_]]), ( parse_url('http://a.org/', P) -> R = P ; R = no ) ), R,
    [[protocol(http), host('a.org'), path(/)], no, [protocol(http), host('a.org'), path(/)]]).

/* An address from its parts. */
law(( member(P, [[protocol(http), host('a.org'), path('/x')], [host('a.org')], [], [protocol(http)],
     [protocol(https), host(h), port(443), path(/)], [protocol(http), host(h), port(80)],
     [protocol(file), path('/tmp/a b')], [protocol(ftp), host(h), user('u:p'), path('/x')],
     [protocol(mailto), path('me@a.org')], [fragment(f), search([x=1]), path('/p'), port(8), host(h),
     protocol(https)], [host("h"), path("/x")], [host(h), foo(1)]]), parse_url(U, P) ), U,
    ['http://a.org/x', '//a.org', //, 'http://', 'https://h:443/', 'http://h', 'file:///tmp/a%20b',
     'ftp://u:p@h/x', 'mailto://me%40a.org', 'https://h:8/p?x=1#f', '//h/x', '//h']).
law(( member(P, [path('/a?b#c%d'), path('/\u00e9\u20ac'), path('/~a-b_c.d!e*f(g)i,j;k:l@m'),
     search([a=1, b='c d', 'e&f'='g=h']), search([]), search([a, b(1), c="s", d='']), search([a='\n']),
     fragment('a b/?'), fragment(''), user('a@b/c')]), parse_url(U, [host(h), P]) ), U,
    ['//h/a%3fb%23c%25d', '//h/%c3%a9%e2%82%ac', '//h/~a-b_c.d%21e%2af%28g%29i,j%3bk:l%40m',
     '//h?a=1&b=c%20d&e%26f=g%3dh', '//h', '//h?a&b=1&c=s&d=', '//h?a=%0D%0A', '//h#a%20b%2f%3f',
     '//h#', '//a%40b%2fc@h']).
law(( member(P, [_, foo, [host(h)|_], [host(_)], [host(h), port('80')], [host(h), search([a=_])]]),
     catch(parse_url(_, P), error(E, _), true) ), E,
    [instantiation_error, type_error(list, foo), instantiation_error, instantiation_error,
     type_error(number, '80'), instantiation_error]).
law(( member(P, [[host(h), search(a)], [host(h), search([a-1])]]),
     ( parse_url(_, P) -> R = yes ; R = no ) ), R, [no, no]).

/* Addresses that are relative to others. */
law(( member(X, [x, 'x/y', './x', '../x', '../../x', '../../../x', '/x', '', '?q=1', '#f', 'x?q#f',
     'x/../y', '/a/../b', 'http://b.org/y', 'ftp:y', '..x']),
     parse_url(X, 'http://a.org/d/e.html?z=1#g', P) ), P,
    [[protocol(http), host('a.org'), path('/d/x')], [protocol(http), host('a.org'), path('/d/x/y')],
     [protocol(http), host('a.org'), path('/d/./x')], [protocol(http), host('a.org'), path('/x')],
     [protocol(http), host('a.org'), path('/../x')], [protocol(http), host('a.org'), path('/../../x')],
     [protocol(http), host('a.org'), path('/x')], [protocol(http), host('a.org'), path('/d/')],
     [protocol(http), host('a.org'), path('/d/'), search([q='1'])],
     [protocol(http), host('a.org'), path('/d/'), fragment(f)], [protocol(http), host('a.org'),
     path('/d/x'), search([q]), fragment(f)], [protocol(http), host('a.org'), path('/d/x/../y')],
     [protocol(http), host('a.org'), path('/a/../b')], [protocol(http), host('b.org'), path('/y')],
     [protocol(ftp), path(y)], [protocol(http), host('a.org'), path('/d/..x')]]).
law(( member(B, ['http://a.org', 'http://u@a.org:81/d/e', 'file:///d/e', '/d/e',
     [protocol(http), host(h), path('/d/e')]]), parse_url(x, B, P) ), P,
    [[protocol(http), host('a.org'), path('/x')],
     [protocol(http), user(u), host('a.org'), port(81), path('/d/x')], [protocol(file), path('/d/x')],
     [protocol(http), host(''), path('/d/x')], [protocol(http), host(h), path('/d/x')]]).
law(( member(X, [x, '../x', '/x', '', '?q=1', '#f', 'x?q#f', '//b.org/y', 'http://b.org',
     'http://b.org/%41', 'mailto:me', 'x%20y', 'x;p']), global_url(X, 'http://a.org/d/e.html', G) ), G,
    ['http://a.org/d/x', 'http://a.org/x', 'http://a.org/x', 'http://a.org/d/', 'http://a.org/d/?q=1',
     'http://a.org/d/e.html#f', 'http://a.org/d/x?q#f', 'http://b.org/y', 'http://b.org',
     'http://b.org/A', 'mailto:me', 'http://a.org/d/x%20y', 'http://a.org/d/x%3bp']).
law(( member(X, ['x y', 'x:y', 'http://b.org/%zz', '\u00e9']),
     catch(global_url(X, 'http://a.org/', _), error(E, _), true) ), E,
    [syntax_error(illegal_url), syntax_error(illegal_url), syntax_error(illegal_url),
     syntax_error(illegal_url)]).
law(( member(X, ['http://a.org/', 'foo:bar', 'a1+b:c', "http://x", 'ab:', 'a.html', 'C:/x', '//a.org',
     '', '1a:b', 'x y:z', 12]), ( is_absolute_url(X) -> R = yes ; R = no ) ), R,
    [yes, yes, yes, yes, yes, no, no, no, no, no, no, no]).
law(( member(X, [_, f(x), `http:`]), catch(is_absolute_url(X), error(E, _), true) ), E,
    [instantiation_error, type_error(atom, f(x)), type_error(atom, [104, 116, 116, 112, 58])]).

/* What an HTTP request names, and the text of a form. */
law(( member(L, ['/a/b?x=1#f', /, '', '/a?b', `/a?x=1&y=2`, '?x', '/%41']), http_location(P, L) ), P,
    [[path('/a/b'), search([x='1']), fragment(f)], [path(/)], [path(/)], [path('/a'), search([b])],
     [path('/a'), search([x='1', y='2'])], [path(/), search([x])], [path('/A')]]).
law(( member(L, [a, '*', "/a", '/a b', 'http://a/b']), ( http_location(_, L) -> R = yes ; R = no ) ), R,
    [no, no, no, no, no]).
law(( member(P, [[path('/a')], [path('/a b'), search([x=1]), fragment(f), host(h)], [search([x=1])],
     []]), http_location(P, L) ), L, ['/a', '/a%20b?x=1', '?x=1', '']).
law(( member(X, [`a=1&b=x+y`, "a", 'a=', '=', '&', 'a=1;b=2', '%c3%a9=%e2%82%ac', 'a=b=c']),
     parse_url_search(X, F) ), F,
    [[a='1', b='x y'], [a], [a=''], [''=''], ['', ''], [a='1', b='2'], [é=€], [a='b=c']]).
law(( member(X, ['a=%zz', 'a b', 'a#b']), ( parse_url_search(X, _) -> R = yes ; R = no ) ), R,
    [no, no, no]).
law(( member(F, [[a=1, b='x y'], [a, b=c], ['\u00e9'='\u20ac', 'a&'='=;+%'], []]),
     parse_url_search(C, F), string_codes(S, C) ), S,
    ["a=1&b=x%20y", "a&b=c", "%c3%a9=%e2%82%ac&a%26=%3d%3b%2b%25", ""]).
law(( member(X, ['a b', 'a+b', "s", 12, '\n', 'a\r\nb', '\u00e9', '%41', '', '~-_./', '\U0001F600']),
     www_form_encode(X, Y) ), Y,
    ['a%20b', 'a%2bb', s, '12', '%0D%0A', 'a%0D%0Ab', '%c3%a9', '%2541', '', '~-_.%2f',
     '%f0%9f%98%80']).
law(( member(Y, ['a+b', '%41', '%C3%A9', '%E9', '%0D%0A', '%0A', 'a%0d%0ab', '%', '%zz', "a%20b", '',
     '%25', '%2525', 'a b']), www_form_encode(X, Y) ), X,
    ['a b', 'A', é, é, '\n', '\n', 'a\nb', '%', '%zz', 'a b', '', '%', '%25', 'a b']).
law(( member(G, [www_form_encode(_, _), www_form_encode(_, f(x)), www_form_encode([], _),
     parse_url_search(_, foo), http_location(foo, _), parse_url_search(_, _)]),
     catch(G, error(E, _), true) ), E,
    [instantiation_error, type_error(atom, f(x)), type_error(atom, []), type_error(list, foo),
     type_error(list, foo), instantiation_error]).

/* Texts with escapes and with the characters themselves, and names of files. */
law(( member(X, ['http://a.org/%C3%A9', 'a%2Fb', 'a+b', '\u00e9', "x%c3%a9", '%e2%82%ac?x=%26',
     'a%0d%0ab']), url_iri(X, Y) ), Y, ['http://a.org/é', 'a/b', 'a+b', é, xé, '€?x=&', 'a\r\nb']).
law(( member(X, ['%zz', '%E9', '\u00e9%41']), ( url_iri(X, _) -> R = yes ; R = no ) ), R, [no, no, no]).
law(( member(Y, ['http://a.org/\u00e9', 'a b', 'a%41', 'a\u20ac+b', '<>"', 'a?b#c&d=e:f/']),
     url_iri(X, Y) ), X,
    ['http://a.org/%c3%a9', 'a%20b', 'a%2541', 'a%e2%82%ac%2bb', '%3c%3e%22', 'a?b#c&d=e:f/']).
law(( member(F, ['/tmp/a b.txt', "/s", '/a%b', '/a//b']), file_name_to_url(F, U) ), U,
    ['file:///tmp/a b.txt', 'file:///s', 'file:///a%b', 'file:///a/b']).
law(( member(U, ['file:///tmp/a%20b.txt', "file:///s", 'http://a/b', 'file:/x', 'FILE:///x']),
     ( file_name_to_url(F, U) -> true ; F = no ) ), F, ['/tmp/a%20b.txt', '/s', no, no, no]).

/* The bytes that the escapes stand for. */
law(( set_url_encoding(A, iso_latin_1), www_form_encode('\u00e9', X),
     catch(www_form_encode('\u20ac', _), error(E, _), true), www_form_encode(Y, '%e9'),
     www_form_encode(Z, '%c3%a9'), parse_url(U, [host(h), path('/\u00e9')]), set_url_encoding(B, utf8),
     www_form_encode('\u00e9', W), set_url_encoding(C, C) ), [A, X, E, Y, Z, U, B, W, C],
    [[utf8, '%e9', representation_error(url_character), é, é, '//h/%e9', iso_latin_1, '%c3%a9', utf8]]).
law(( member(N, [foo, _]), catch(set_url_encoding(_, N), error(E, _), true) ), E,
    [type_error(oneof([utf8, iso_latin_1]), foo), instantiation_error]).
law(( member(G, [parse_url('http://a.org/b?c=1#d', _), parse_url(_, [host(h)]),
     parse_url(x, 'http://a.org', _), global_url(x, 'http://a.org/', _), is_absolute_url('http:x'),
     http_location(_, '/a'), www_form_encode(a, _), www_form_encode(_, a), url_iri('%41', _),
     url_iri(_, a), parse_url_search(`a=1`, _), file_name_to_url('/x', _),
     file_name_to_url(_, 'file:///x')]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x, x, x, x, x, x, x, x, x]).

:- initialization(( check_laws(addresses), halt )).
