:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

% Unquoted words, quoted data, and variables occupy different lexical classes.
law(( current_prolog_flag(unicode_syntax_version,V), atom(V), V \== '',
      current_prolog_flag(unicode_atoms,Mode) ), Mode, [accept]).
law(term_string(_, "2'"), _, raises(syntax_error(end_of_file))).
law(string_bytes(S, [237,160,128,97,237,191,191], utf8), S, ["\ufffda\ufffd"]).
law(term_string(_, "café", [unicode_atoms(reject)]), _, raises(syntax_error(non_ascii_atom))).
law(term_string(_, "cafe\u0301", [unicode_atoms(error)]), _, raises(syntax_error(non_nfc_atom))).
law(term_string(T, "'cafe\u0301'", [unicode_atoms(reject)]), T, ['cafe\u0301']).
law(term_string(T, "f(Café,\"β\")", [unicode_atoms(reject),variable_names(Ns)]),
    T-Ns, [f(V,"β")-['Café'=V]]).
law(term_string(T, "⊕", [unicode_atoms(reject)]), T, [⊕]).
law(term_string(_, "x", [unicode_atoms(other)]), _, raises(domain_error(unicode_atoms,other))).
law(term_string(T, "café", [unicode_atoms(reject),unicode_atoms(accept)]), T, [café]).
law(( atom_codes(A,[97,769]), with_output_to(atom(Q),writeq(A)) ), Q, ['\'a\u0301\'']).

% A stream takes the default at open. An explicit override lasts for one read.
law(( setup_call_cleanup(set_prolog_flag(unicode_atoms,reject),
                         open_string("café. café. café.",S),
                         set_prolog_flag(unicode_atoms,accept)),
      setup_call_cleanup(true,
           ( stream_property(S,unicode_atoms(M)), read_term(S,T,[unicode_atoms(accept)]),
             catch(read(S,_),error(E,_),true), set_stream(S,unicode_atoms(accept)),read(S,U) ),
           close(S)) ), [M,T,E,U], [[reject,café,syntax_error(non_ascii_atom),café]]).

% With the optional normalization service active, error tests the actual
% canonical form. A combining mark by itself does not settle that question.
normalizer :-
    (   current_predicate(system:'$unicode_version'/1)
    ->  catch('$unicode_version'(_), error(existence_error(library,unicode),_), fail)
    ;   exists_source(library(unicode))
    ).
law(( normalizer -> term_string(T, "cafe\u0301", [unicode_atoms(nfc)]), T == café,
      term_string(H, "\u1100\u1161", [unicode_atoms(nfc)]), H == 가,
      term_string(B, "สวัสดี", [unicode_atoms(error)]), B == 'สวัสดี',
      term_string(A, "'cafe\u0301'", [unicode_atoms(nfc)]), A \== T,
      current_prolog_flag(atom_normalize_hook,true), unload_file(library(unicode)),
      current_prolog_flag(atom_normalize_hook,false) ; true ), ok, [ok]).
law(( normalizer ->
      engine_create(X, (term_string(T, "cafe\u0301", [unicode_atoms(nfc)]),
                        current_prolog_flag(atom_normalize_hook,X), T == café), E),
      engine_next(E,true), engine_destroy(E), current_module(unicode),
      current_prolog_flag(atom_normalize_hook,false),
      term_string(café, "cafe\u0301", [unicode_atoms(nfc)]), unload_file(library(unicode))
      ; true ), ok, [ok]).
law(( normalizer -> term_string(_, "abc", [unicode_atoms(nfc)]), unicode_nfd(café,D), D == 'cafe\u0301',
      unicode_nfc(D,café), unicode_nfkc('ℌ','H'), unicode_casefold('Straße',strasse),
      unicode_map('café',cafe,[decompose, stripmark]),
      unicode_map(ab,Boundaries,[charbound]), atom_codes(Boundaries,[255,97,255,98]),
      unicode_nfkc_casefold('ﬀ',ff), unicode_nfc([97,0,101,769],A), atom_codes(A,[97,0,233]),
      unicode_version(V), atom(V), unicode_codepoint_valid(0), \+ unicode_codepoint_valid(55296)
    ; true ), ok, [ok]).

law(term_string(T,"%hello\ntrue",[comments(C),subterm_positions(P),term_position(Start)]),
    T-C-P-Start,[true-['$stream_position'(0,0,0,0)-"%hello"]-(7-11)-'$stream_position'(7,1,0,7)]).
law(term_string(_,"%hello\ntrue",[comments(C)]),C,[[(-)-"%hello"]]).
law(term_string(T,"%hello",[subterm_positions(P)]),T-P,[end_of_file-(5-16)]).
law((open_string("",S),read_term(S,T,[term_position(Start),subterm_positions(P)]),close(S)),
    T-Start-P,[end_of_file-'$stream_position'(-1,1,-1,0)-(-1-10)]).
law((open_string("café.",S),
     setup_call_cleanup(true,read_clause(S,_,[unicode_atoms(reject),syntax_errors(error)]),close(S))),
    _, raises(syntax_error(non_ascii_atom))).

:- dynamic heard/1.
warnings(Goal, Messages) :-
    setup_call_cleanup(
        asserta((user:thread_message_hook(singletons(T,N), warning, _) :-
                    assertz(heard(T-N))), Ref),
        once(Goal),
        erase(Ref)),
    findall(M,retract(heard(M)),Messages).
law(warnings(term_string(_,"a(_,_a,_A,_0,A)",[singletons(warning)]),Ms),
    Ms,[[a(_,_,_,_,_)-['_a','A']]]).
law(warnings(term_string(f(x),"f(A)",[singletons(warning)]),Ms),Ms,[[f(x)-['A']]]).
law(warnings(term_string(_,"a(X)",[singletons(warning),singletons(L)]),Ms),
    L-Ms,[['X'=_]-[]]).
law(warnings(term_string(_,"a(X)",[singletons(L),singletons(warning)]),Ms),
    L-Ms,[_-[a(_)-['X']]]).
law((open_string("a(X).",S),warnings(read_term(S,_,[singletons(warning)]),Ms),close(S)),
    Ms,[[a(_)-['X']]]).

:- initialization(( check_laws(reading_words), halt )).
