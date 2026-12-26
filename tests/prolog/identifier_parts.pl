:- use_module(laws).
:- use_module(library(atom)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Identifiers, their parts and styles. */
law(( member(I, [sourceCodeURI, 'OneTwo', one_two, 'ONE_TWO', 'parseURIFast', 'URIParser', aBcD, 'A1B2',
     aB1, one2Two, x86_64, 'a-b c.d', a__b, a_, "OneTwo", 12, '', '\u00e9t\u00e9\u00c9t\u00e9']),
     identifier_parts(I, P) ), P,
    [[source, code, 'URI'], [one, two], [one, two], ['ONE', 'TWO'], [parse, urifast], [uriparser],
     [a, bc, 'D'], [a1b2], [a, b1], [one2two], [x86, '64'], [a, b, c, d], [a, b], [a], [one, two],
     ['12'], [], [été, été]]).
law(( member(I, [-, ->, :-, !, ;, ',', '--']), identifier_parts(I, P) ), P,
    [[-], [->], [:-], [!], [;], [','], [--]]).
law(( member(I, ['_', '_a', ' a', ';;', '+a', '-_', '(']),
     ( identifier_parts(I, _) -> R = yes ; R = no ) ), R, [no, no, no, no, no, no, no]).
law(( member(S, ['OneTwo', oneTwo, one_two, 'One_Two', style(true, false, ' '),
     style(false, true, '::')]), member(P, [[one, two, three], [one], ['URI', one], [a, 1],
     ["one", '\u00e9t\u00e9']]), join_identifier_parts(S, P, I) ), I,
    ['OneTwoThree', 'One', 'URIOne', 'A1', 'OneÉté', oneTwoThree, one, 'URIOne', a1, oneÉté,
     one_two_three, one, 'URI_one', a_1, one_été, 'One_Two_Three', 'One', 'URI_One', 'A_1', 'One_Été',
     'One two three', 'One', 'URI one', 'A 1', 'One été', 'one::Two::Three', one, 'URI::One', 'a::1',
     'one::Été']).
law(( member(S-P, [one_two-[], foo-[a], 'OneTwo'-[a, ''], one_two-foo]),
     ( join_identifier_parts(S, P, _) -> R = yes ; R = no ) ), R, [no, no, no, no]).
law(( member(S-I, ['OneTwo'-one_two, oneTwo-'One_Two_URI', one_two-sourceCodeURI,
     'One_Two'-sourceCodeURI, style(true, true, '-')-abcDef]), restyle_identifier(S, I, R) ), R,
    ['OneTwo', oneTwoURI, source_code_URI, 'Source_Code_URI', 'Abc-Def']).
law(( member(G, [identifier_parts(f(x), _), join_identifier_parts(one_two, [_], _),
     join_identifier_parts('OneTwo', _, _)]), catch(G, error(E, _), true) ), E,
    [type_error(atom, f(x)), instantiation_error, instantiation_error]).
law(( member(G, [identifier_parts(oneTwo, _), join_identifier_parts(one_two, [a, b], _),
     restyle_identifier('OneTwo', one_two, _)]), call_cleanup(G, D = yes) ), D, [yes, yes, yes]).

:- initialization(( check_laws(identifier_parts), halt )).
