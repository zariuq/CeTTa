/* SWI-PeTTa portable stdlib shim matching CeTTa's integer, str, json, fs,
 * and system libraries so unmodified PeTTa programs (including lib/lean_kernel.metta,
 * lib/lean_check.metta, and lib/lean_search.metta) run identically on SWI-PeTTa
 * (stable-fixed / main-fixed) and CeTTa PeTTa. */

:- use_module(library(lists)).

/* ---- Fresh-output wrapper for all public shim predicates ----
 * SWI-PeTTa compiles `(let PATTERN (f ...) BODY)` by unifying PATTERN with
 * f's output argument before invoking f. Wrapping every public namespace:name
 * predicate (`swi:`, `integer:`, `str:`, `json:`, `fs:`, `system:`) so its
 * body computes into a fresh variable and unifies with Out afterwards guarantees
 * that pre-bound output patterns never steer builtins, coerce strings to atoms,
 * raise Prolog type errors, or suppress side effects such as `system:exit`. */

:- dynamic swi_shim_file/1.
:- dynamic swi_shim_wrapped/2.
:- prolog_load_context(file, F),
   retractall(swi_shim_file(_)),
   retractall(swi_shim_wrapped(_, _)),
   assertz(swi_shim_file(F)).

user:term_expansion((Head :- Body), Expanded) :-
    prolog_load_context(file, File),
    swi_shim_file(File),
    compound(Head),
    Head =.. [F|Args],
    sub_atom(F, _, 1, _, ':'),
    \+ sub_atom(F, 0, 9, _, 'swi_impl_'),
    append(InArgs, [_OutPat], Args),
    length(Args, Arity),
    atom_concat('swi_impl_', F, ImplF),
    ImplHead =.. [ImplF|Args],
    ( swi_shim_wrapped(F, Arity)
    -> Expanded = (ImplHead :- Body)
    ;  assertz(swi_shim_wrapped(F, Arity)),
       length(InArgs, InArity),
       length(WrapInVars, InArity),
       append(WrapInVars, [Out], WrapArgs),
       append(WrapInVars, [Fresh], ImplArgs),
       WrapHead =.. [F|WrapArgs],
       ImplCall =.. [ImplF|ImplArgs],
       Expanded = [(ImplHead :- Body), (WrapHead :- ImplCall, Fresh = Out)]
    ).

/* ---- Import interception for CeTTa native-backed stdlib wrapper files ---- */

swi_shim_stdlib_names(['integer.metta', 'str.metta', 'json.metta', 'fs.metta', 'system.metta']).

'swi:mark-stdlib-loaded'(true) :-
    ( source_file(swi_shim_stdlib_names(_), ThisFile)
    -> file_directory_name(ThisFile, PettaDir),
       file_directory_name(PettaDir, LibDir),
       Dirs0 = [LibDir, PettaDir]
    ;  Dirs0 = [] ),
    ( findall(WD, working_dir(WD), WDs0) -> true ; WDs0 = [] ),
    ( current_working_dir(Cwd) -> WDs = [Cwd|WDs0] ; WDs = WDs0 ),
    findall(Sub, (member(W, WDs), (Sub = W ; directory_file_path(W, lib, Sub))), WDirs),
    append(WDirs, Dirs0, Dirs),
    swi_shim_stdlib_names(Names),
    forall(
        ( member(Dir, Dirs),
          member(Name, Names),
          directory_file_path(Dir, Name, Candidate),
          exists_file(Candidate),
          absolute_file_name(Candidate, CanonPath, [access(read), file_errors(fail)])
        ),
        ( metta_import_state('&self', CanonPath, loaded)
        -> true
        ;  assertz(metta_import_state('&self', CanonPath, loaded))
        )
    ).

/* ---- Helpers: text, bytes, and strict RFC-3629 UTF-8 ---- */

swi_text_string(X, S) :- string(X), !, S = X.
swi_text_string(X, S) :- atom(X), !, atom_string(X, S).

swi_text_bytes(['RawBytes', Bytes], Bytes) :- !, is_list(Bytes).
swi_text_bytes(X, Bytes) :-
    swi_text_string(X, S),
    string_codes(S, Codes),
    swi_encode_utf8(Codes, Bytes).

/* Strict RFC-3629 UTF-8 encoder (rejects surrogates and out-of-range codes). */
swi_encode_utf8([], []).
swi_encode_utf8([C|Cs], Bytes) :-
    integer(C), C >= 0, C =< 0x10FFFF,
    ( C < 0x80
    -> Bytes = [C|Rest]
    ; C < 0x800
    -> B0 is 0xC0 \/ (C >> 6),
       B1 is 0x80 \/ (C /\ 0x3F),
       Bytes = [B0, B1|Rest]
    ; C < 0xD800
    -> B0 is 0xE0 \/ (C >> 12),
       B1 is 0x80 \/ ((C >> 6) /\ 0x3F),
       B2 is 0x80 \/ (C /\ 0x3F),
       Bytes = [B0, B1, B2|Rest]
    ; C > 0xDFFF, C < 0x10000
    -> B0 is 0xE0 \/ (C >> 12),
       B1 is 0x80 \/ ((C >> 6) /\ 0x3F),
       B2 is 0x80 \/ (C /\ 0x3F),
       Bytes = [B0, B1, B2|Rest]
    ; C >= 0x10000
    -> B0 is 0xF0 \/ (C >> 18),
       B1 is 0x80 \/ ((C >> 12) /\ 0x3F),
       B2 is 0x80 \/ ((C >> 6) /\ 0x3F),
       B3 is 0x80 \/ (C /\ 0x3F),
       Bytes = [B0, B1, B2, B3|Rest]
    ),
    swi_encode_utf8(Cs, Rest).

/* Strict RFC-3629 UTF-8 decoder (rejects invalid bytes, overlongs,
 * UTF-8-encoded surrogates U+D800..U+DFFF, and codepoints > U+10FFFF). */
swi_strict_utf8([], []).
swi_strict_utf8([B0|Bs], [B0|Cs]) :-
    B0 < 0x80, !,
    swi_strict_utf8(Bs, Cs).
swi_strict_utf8([B0, B1|Bs], [CP|Cs]) :-
    B0 >= 0xC2, B0 =< 0xDF,
    B1 >= 0x80, B1 =< 0xBF, !,
    CP is ((B0 /\ 0x1F) << 6) \/ (B1 /\ 0x3F),
    swi_strict_utf8(Bs, Cs).
swi_strict_utf8([B0, B1, B2|Bs], [CP|Cs]) :-
    ( B0 =:= 0xE0 -> B1 >= 0xA0, B1 =< 0xBF
    ; B0 >= 0xE1, B0 =< 0xEC -> B1 >= 0x80, B1 =< 0xBF
    ; B0 =:= 0xED -> B1 >= 0x80, B1 =< 0x9F
    ; (B0 =:= 0xEE ; B0 =:= 0xEF), B1 >= 0x80, B1 =< 0xBF ),
    B2 >= 0x80, B2 =< 0xBF, !,
    CP is ((B0 /\ 0x0F) << 12) \/ ((B1 /\ 0x3F) << 6) \/ (B2 /\ 0x3F),
    swi_strict_utf8(Bs, Cs).
swi_strict_utf8([B0, B1, B2, B3|Bs], [CP|Cs]) :-
    ( B0 =:= 0xF0 -> B1 >= 0x90, B1 =< 0xBF
    ; B0 >= 0xF1, B0 =< 0xF3 -> B1 >= 0x80, B1 =< 0xBF
    ; B0 =:= 0xF4, B1 >= 0x80, B1 =< 0x8F ),
    B2 >= 0x80, B2 =< 0xBF,
    B3 >= 0x80, B3 =< 0xBF, !,
    CP is ((B0 /\ 0x07) << 18) \/ ((B1 /\ 0x3F) << 12) \/ ((B2 /\ 0x3F) << 6) \/ (B3 /\ 0x3F),
    swi_strict_utf8(Bs, Cs).

swi_valid_scalar(C) :-
    integer(C), C >= 0, C =< 0x10FFFF,
    ( C < 0xD800 ; C > 0xDFFF ).

/* ---- integer library (exact arbitrary-precision two's-complement GMP) ---- */

'integer:and'(X, Y, Out) :-
    ( integer(X), integer(Y) -> Out is X /\ Y
    ; Out = ['Error', ['integer:and', X, Y], "expected an integer"] ).

'integer:or'(X, Y, Out) :-
    ( integer(X), integer(Y) -> Out is X \/ Y
    ; Out = ['Error', ['integer:or', X, Y], "expected an integer"] ).

'integer:xor'(X, Y, Out) :-
    ( integer(X), integer(Y) -> Out is X xor Y
    ; Out = ['Error', ['integer:xor', X, Y], "expected an integer"] ).

'integer:not'(X, Out) :-
    ( integer(X) -> Out is \X
    ; Out = ['Error', ['integer:not', X], "expected an integer"] ).

'integer:bit-length'(X, Out) :-
    ( integer(X)
    -> Abs is abs(X),
       ( Abs =:= 0 -> Out = 0 ; Out is msb(Abs) + 1 )
    ; Out = ['Error', ['integer:bit-length', X], "expected an integer"] ).

'integer:bit-count'(X, Out) :-
    ( integer(X)
    -> Abs is abs(X),
       Out is popcount(Abs)
    ; Out = ['Error', ['integer:bit-count', X], "expected an integer"] ).

'integer:shift-left'(X, N, Out) :-
    ( integer(X), integer(N), N >= 0
    -> ( X =:= 0 -> Out = 0
       ; catch(Out is X << N, _,
               Out = ['Error', ['integer:shift-left', X, N], "shift out of range"]) )
    ; Out = ['Error', ['integer:shift-left', X, N], "expected an integer and a non-negative count"] ).

'integer:shift-right'(X, N, Out) :-
    ( integer(X), integer(N), N >= 0
    -> ( X =:= 0 -> Out = 0
       ; Abs is abs(X),
         BL is msb(Abs) + 1,
         ( N >= BL
         -> ( X >= 0 -> Out = 0 ; Out = -1 )
         ;  Out is X >> N ) )
    ; Out = ['Error', ['integer:shift-right', X, N], "expected an integer and a non-negative count"] ).

'integer:pow-mod'(Base, Exp, Mod, Out) :-
    ( integer(Base), integer(Exp), integer(Mod)
    -> ( Mod =:= 0
       -> Out = ['Error', ['integer:pow-mod', Base, Exp, Mod], "expected a nonzero modulus"]
       ;  AbsM is abs(Mod),
          ( Exp < 0
          -> ( swi_mod_inv(Base, AbsM, Inv)
             -> PosExp is -Exp,
                swi_powm_pos(Inv, PosExp, AbsM, Z0),
                swi_powm_sign(Z0, Mod, Out)
             ;  Out = ['Error', ['integer:pow-mod', Base, Exp, Mod], "expected a base invertible for the modulus"] )
          ;  swi_powm_pos(Base, Exp, AbsM, Z0),
             swi_powm_sign(Z0, Mod, Out) ) )
    ; Out = ['Error', ['integer:pow-mod', Base, Exp, Mod], "expected integers"] ).

swi_powm_pos(_, _, 1, 0) :- !.
swi_powm_pos(Base, Exp, AbsM, Z) :-
    B0 is Base mod AbsM,
    Z is powm(B0, Exp, AbsM).

swi_powm_sign(Z0, Mod, Out) :-
    ( Mod < 0, Z0 =\= 0 -> Out is Z0 + Mod ; Out = Z0 ).

/* Extended Euclidean modular inverse modulo positive M (matching mpz_invert). */
swi_mod_inv(_, 1, 0) :- !.
swi_mod_inv(A, M, Inv) :-
    A0 is A mod M,
    swi_egcd(M, A0, 0, 1, G, T),
    G =:= 1,
    Inv is T mod M.

swi_egcd(R0, 0, T0, _, R0, T0) :- !.
swi_egcd(R0, R1, T0, T1, G, T) :-
    Q is R0 div R1,
    R2 is R0 - Q * R1,
    T2 is T0 - Q * T1,
    swi_egcd(R1, R2, T1, T2, G, T).

'integer:digits'(X, Base, Out) :-
    ( integer(X), integer(Base), Base >= 2, Base =< 36
    -> Abs is abs(X),
       format(string(Out), '~*r', [Base, Abs])
    ; Out = ['Error', ['integer:digits', X, Base], "expected an integer and a base from 2 to 36"] ).

/* ---- str library (UTF-8 byte & codepoint operations matching src/str_natives.c) ---- */

'str:byte-length'(Text, Out) :-
    ( swi_text_bytes(Text, Bytes)
    -> length(Bytes, Out)
    ; Out = ['Error', ['str:byte-length', Text], 'expected text argument'] ).

'str:byte-slice'(Text, Start, End, Out) :-
    ( swi_text_bytes(Text, Bytes), integer(Start), integer(End), Start >= 0, End >= 0
    -> length(Bytes, Len),
       ( Start =< End, End =< Len
       -> SliceLen is End - Start,
          swi_drop_n(Start, Bytes, Rest),
          swi_take_n(SliceLen, Rest, SliceBytes),
          ( swi_strict_utf8(SliceBytes, Codes)
          -> string_codes(Out, Codes)
          ;  Out = ['RawBytes', SliceBytes] )
       ; Out = ['Error', ['str:byte-slice', Text, Start, End], ['StrSliceOutsideTextV1', Len]] )
    ; Out = ['Error', ['str:byte-slice', Text, Start, End], 'expected text, non-negative start, non-negative end'] ).

swi_drop_n(0, L, L) :- !.
swi_drop_n(N, [_|T], R) :- N > 0, N1 is N - 1, swi_drop_n(N1, T, R).

swi_take_n(0, _, []) :- !.
swi_take_n(N, [H|T], [H|R]) :- N > 0, N1 is N - 1, swi_take_n(N1, T, R).

'str:concat'(A, B, Out) :-
    ( swi_text_string(A, SA), swi_text_string(B, SB)
    -> string_concat(SA, SB, Out)
    ; swi_text_bytes(A, BA), swi_text_bytes(B, BB)
    -> append(BA, BB, BAll),
       ( swi_strict_utf8(BAll, Codes) -> string_codes(Out, Codes) ; Out = ['RawBytes', BAll] )
    ; Out = ['Error', ['str:concat', A, B], 'expected two text arguments'] ).

'str:join'(Sep, Parts, Out) :-
    ( swi_text_string(Sep, SSep), is_list(Parts),
      maplist(swi_text_string, Parts, SParts)
    -> atomics_to_string(SParts, SSep, Out)
    ; Out = ['Error', ['str:join', Sep, Parts], 'expected separator and expression of text'] ).

'str:split'(Sep, Text, Out) :-
    ( swi_text_string(Sep, SSep), swi_text_string(Text, SText)
    -> ( SSep == ""
       -> Out = ['Error', ['str:split', Sep, Text], 'separator must be non-empty']
       ;  swi_split_exact(SText, SSep, Out) )
    ; Out = ['Error', ['str:split', Sep, Text], 'expected separator and text'] ).

swi_split_exact(Text, Sep, [Head|Tail]) :-
    sub_string(Text, Before, SepLen, After, Sep), !,
    sub_string(Text, 0, Before, _, Head),
    Start is Before + SepLen,
    sub_string(Text, Start, After, 0, Rest),
    swi_split_exact(Rest, Sep, Tail).
swi_split_exact(Text, _, [Text]).

'str:split-whitespace'(Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       swi_split_ws_codes(Codes, Parts),
       maplist(string_codes, Out, Parts)
    ; Out = ['Error', ['str:split-whitespace', Text], 'expected text argument'] ).

swi_ascii_ws(C) :- C =:= 32 ; (C >= 9, C =< 13).

swi_split_ws_codes([], []) :- !.
swi_split_ws_codes([C|Cs], Out) :-
    swi_ascii_ws(C), !,
    swi_split_ws_codes(Cs, Out).
swi_split_ws_codes(Cs, [Word|Rest]) :-
    swi_take_non_ws(Cs, Word, Tail),
    swi_split_ws_codes(Tail, Rest).

swi_take_non_ws([], [], []) :- !.
swi_take_non_ws([C|Cs], [], [C|Cs]) :- swi_ascii_ws(C), !.
swi_take_non_ws([C|Cs], [C|W], Tail) :- swi_take_non_ws(Cs, W, Tail).

'str:find'(Text, Needle, Out) :-
    ( swi_text_bytes(Text, HBytes), swi_text_bytes(Needle, NBytes)
    -> ( swi_bytes_find(HBytes, NBytes, 0, Pos)
       -> Out = Pos
       ;  Out = ['TextNotFound', Needle] )
    ; Out = ['Error', ['str:find', Text, Needle], 'expected text and search text'] ).

'str:find-index'(Sub, Text, Out) :-
    ( swi_text_string(Sub, SSub), swi_text_string(Text, SText)
    -> ( sub_string(SText, Before, _, _, SSub)
       -> Out = Before
       ;  Out = -1 )
    ; swi_text_bytes(Sub, NBytes), swi_text_bytes(Text, HBytes)
    -> ( swi_bytes_find(HBytes, NBytes, 0, At)
       -> swi_take_n(At, HBytes, Prefix),
          ( swi_strict_utf8(Prefix, Codes)
          -> length(Codes, Out)
          ;  Out = ['Error', ['str:find-index', Sub, Text], ['StrMalformedUtf8V1', 0]] )
       ;  Out = -1 )
    ; Out = ['Error', ['str:find-index', Sub, Text], 'expected a substring and a text'] ).

swi_bytes_find(_, [], Pos, Pos) :- !.
swi_bytes_find(H, N, Pos, Found) :-
    ( append(N, _, H)
    -> Found = Pos
    ;  H = [_|Tail],
       Pos1 is Pos + 1,
       swi_bytes_find(Tail, N, Pos1, Found) ).

'str:starts-with'(Text, Prefix, Out) :-
    ( swi_text_bytes(Text, TBytes), swi_text_bytes(Prefix, PBytes)
    -> ( append(PBytes, _, TBytes) -> Out = true ; Out = false )
    ; Out = ['Error', ['str:starts-with', Text, Prefix], 'expected text and prefix'] ).

'str:ends-with'(Text, Suffix, Out) :-
    ( swi_text_bytes(Text, TBytes), swi_text_bytes(Suffix, SBytes)
    -> ( append(_, SBytes, TBytes) -> Out = true ; Out = false )
    ; Out = ['Error', ['str:ends-with', Text, Suffix], 'expected text and suffix'] ).

'str:trim'(Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       swi_drop_leading_ws(Codes, C1),
       reverse(C1, R1),
       swi_drop_leading_ws(R1, R2),
       reverse(R2, C2),
       string_codes(Out, C2)
    ; Out = ['Error', ['str:trim', Text], 'expected text argument'] ).

swi_drop_leading_ws([C|Cs], Out) :- swi_ascii_ws(C), !, swi_drop_leading_ws(Cs, Out).
swi_drop_leading_ws(Cs, Cs).

'str:compare'(A, B, Out) :-
    ( swi_text_bytes(A, BA), swi_text_bytes(B, BB)
    -> swi_cmp_bytes(BA, BB, Out)
    ; Out = ['Error', ['str:compare', A, B], 'expected two text arguments'] ).

swi_cmp_bytes([], [], 0) :- !.
swi_cmp_bytes([], [_|_], -1) :- !.
swi_cmp_bytes([_|_], [], 1) :- !.
swi_cmp_bytes([X|Xs], [Y|Ys], Out) :-
    ( X < Y -> Out = -1
    ; X > Y -> Out = 1
    ; swi_cmp_bytes(Xs, Ys, Out) ).

'str:codepoint-count'(Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       ( maplist(swi_valid_scalar, Codes)
       -> length(Codes, Out)
       ;  Out = ['Error', ['str:codepoint-count', Text], ['StrMalformedUtf8V1', 0]] )
    ; Text = ['RawBytes', _]
    -> Out = ['Error', ['str:codepoint-count', Text], ['StrMalformedUtf8V1', 0]]
    ; Out = ['Error', ['str:codepoint-count', Text], 'expected text argument'] ).

'str:codepoints'(Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       ( maplist(swi_valid_scalar, Codes)
       -> maplist(swi_code_to_one_str, Codes, Out)
       ;  Out = ['Error', ['str:codepoints', Text], ['StrMalformedUtf8V1', 0]] )
    ; Text = ['RawBytes', _]
    -> Out = ['Error', ['str:codepoints', Text], ['StrMalformedUtf8V1', 0]]
    ; Out = ['Error', ['str:codepoints', Text], 'expected text argument'] ).

swi_code_to_one_str(C, S) :- string_codes(S, [C]).

'str:codepoint-values'(Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       ( maplist(swi_valid_scalar, Codes)
       -> Out = Codes
       ;  Out = ['Error', ['str:codepoint-values', Text], ['StrMalformedUtf8V1', 0]] )
    ; Text = ['RawBytes', _]
    -> Out = ['Error', ['str:codepoint-values', Text], ['StrMalformedUtf8V1', 0]]
    ; Out = ['Error', ['str:codepoint-values', Text], 'expected text argument'] ).

'str:byte-values'(Text, Out) :-
    ( swi_text_bytes(Text, Bytes)
    -> Out = Bytes
    ; Out = ['Error', ['str:byte-values', Text], 'expected text argument'] ).

'str:from-bytes'(Items, Out) :-
    ( is_list(Items)
    -> ( swi_check_bytes(Items, 0, BadIdx)
       -> Out = ['Error', ['str:from-bytes', Items], ['StrNotAByteV1', BadIdx]]
       ;  ( swi_strict_utf8(Items, Codes)
          -> string_codes(Out, Codes)
          ;  Out = ['RawBytes', Items] ) )
    ; Out = ['Error', ['str:from-bytes', Items], 'expected a list of byte values'] ).

swi_check_bytes([B|_], Idx, Idx) :-
    \+ (integer(B), B >= 0, B =< 255), !.
swi_check_bytes([_|Bs], Idx, BadIdx) :-
    Idx1 is Idx + 1,
    swi_check_bytes(Bs, Idx1, BadIdx).

'str:from-codepoints'(Items, Out) :-
    ( is_list(Items)
    -> swi_collect_codepoints(Items, 0, Result),
       ( Result = ok(Codes)
       -> string_codes(Out, Codes)
       ;  Result = bad(Idx),
          Out = ['Error', ['str:from-codepoints', Items], ['StrNotACodepointV1', Idx]] )
    ; Out = ['Error', ['str:from-codepoints', Items], 'expected a list of codepoints'] ).

swi_collect_codepoints([], _, ok([])).
swi_collect_codepoints([Item|Rest], Idx, Result) :-
    ( swi_item_to_codepoint(Item, C)
    -> Idx1 is Idx + 1,
       swi_collect_codepoints(Rest, Idx1, RestRes),
       ( RestRes = ok(Cs) -> Result = ok([C|Cs]) ; Result = RestRes )
    ;  Result = bad(Idx) ).

swi_item_to_codepoint(C, C) :-
    swi_valid_scalar(C), !.
swi_item_to_codepoint(S, C) :-
    string(S),
    string_codes(S, [C]),
    swi_valid_scalar(C).

swi_valid_char_class(Class) :-
    memberchk(Class, [digit, lower, upper, alpha, alnum, word, xdigit,
                      ascii, blank, space, print, graph, cntrl, punct]).

'str:is-all-in'(Class, Text, Out) :-
    ( atom(Class), swi_valid_char_class(Class)
    -> ( swi_text_string(Text, S)
       -> string_codes(S, Codes),
          ( maplist(swi_valid_scalar, Codes)
          -> ( swi_codes_all_in(Class, Codes) -> Out = true ; Out = false )
          ;  Out = ['Error', ['str:is-all-in', Class, Text], ['StrMalformedUtf8V1', 0]] )
       ; Text = ['RawBytes', _]
       -> Out = ['Error', ['str:is-all-in', Class, Text], ['StrMalformedUtf8V1', 0]]
       ; Out = ['Error', ['str:is-all-in', Class, Text], 'expected text argument'] )
    ; Out = ['Error', ['str:is-all-in', Class, Text], 'expected a character class and text'] ).

'str:is-initial-in'(Class, Text, Out) :-
    ( atom(Class), swi_valid_char_class(Class)
    -> ( swi_text_string(Text, S)
       -> string_codes(S, Codes),
          ( maplist(swi_valid_scalar, Codes)
          -> ( Codes = [C|_], swi_code_in_class(Class, C) -> Out = true ; Out = false )
          ;  Out = ['Error', ['str:is-initial-in', Class, Text], ['StrMalformedUtf8V1', 0]] )
       ; Text = ['RawBytes', _]
       -> Out = ['Error', ['str:is-initial-in', Class, Text], ['StrMalformedUtf8V1', 0]]
       ; Out = ['Error', ['str:is-initial-in', Class, Text], 'expected text argument'] )
    ; Out = ['Error', ['str:is-initial-in', Class, Text], 'expected a character class and text'] ).

'str:is-alphanumeric'(Text, Out) :- 'str:is-all-in'(alnum, Text, Out).
'str:is-lower-initial'(Text, Out) :- 'str:is-initial-in'(lower, Text, Out).
'str:is-upper-initial'(Text, Out) :- 'str:is-initial-in'(upper, Text, Out).

'str:is-lower-word'(Text, Out) :- swi_word_check(lower, 'str:is-lower-word', Text, Out).
'str:is-upper-word'(Text, Out) :- swi_word_check(upper, 'str:is-upper-word', Text, Out).

swi_word_check(InitClass, Name, Text, Out) :-
    ( swi_text_string(Text, S)
    -> string_codes(S, Codes),
       ( maplist(swi_valid_scalar, Codes)
       -> ( Codes = [C|Rest], swi_code_in_class(InitClass, C), swi_codes_all_in(word, Rest)
          -> Out = true ; Out = false )
       ;  Out = ['Error', [Name, Text], ['StrMalformedUtf8V1', 0]] )
    ; Out = ['Error', [Name, Text], 'expected text argument'] ).

swi_codes_all_in(_, []).
swi_codes_all_in(Class, [C|Rest]) :-
    swi_code_in_class(Class, C),
    swi_codes_all_in(Class, Rest).

swi_code_in_class(digit, C)  :- C >= 0'0, C =< 0'9.
swi_code_in_class(lower, C)  :- C >= 0'a, C =< 0'z.
swi_code_in_class(upper, C)  :- C >= 0'A, C =< 0'Z.
swi_code_in_class(alpha, C)  :- (C >= 0'a, C =< 0'z) ; (C >= 0'A, C =< 0'Z).
swi_code_in_class(alnum, C)  :- swi_code_in_class(alpha, C) ; swi_code_in_class(digit, C).
swi_code_in_class(word, C)   :- swi_code_in_class(alnum, C) ; C =:= 0'_.
swi_code_in_class(xdigit, C) :- swi_code_in_class(digit, C) ; (C >= 0'a, C =< 0'f) ; (C >= 0'A, C =< 0'F).
swi_code_in_class(ascii, C)  :- C >= 0, C =< 127.
swi_code_in_class(blank, C)  :- C =:= 32 ; C =:= 9.
swi_code_in_class(space, C)  :- memberchk(C, [32, 9, 10, 11, 12, 13]).
swi_code_in_class(print, C)  :- C >= 32, C =< 126.
swi_code_in_class(graph, C)  :- C >= 33, C =< 126.
swi_code_in_class(cntrl, C)  :- (C >= 0, C =< 31) ; C =:= 127.
swi_code_in_class(punct, C)  :- swi_code_in_class(graph, C), \+ swi_code_in_class(alnum, C).

/* Strict symbol/string conversions matching src/str_natives.c:593-613. */
'str:symbol->string'(Sym, Out) :-
    ( atom(Sym) -> atom_string(Sym, Out)
    ; Out = ['Error', ['str:symbol->string', Sym], 'expected a symbol'] ).

'str:string->symbol'(Text, Out) :-
    ( string(Text)
    -> string_codes(Text, Codes),
       ( Codes == []
       -> Out = ['Error', ['str:string->symbol', Text], ['StrEmptySymbolV1', 0]]
       ; nth0(NulPos, Codes, 0)
       -> Out = ['Error', ['str:string->symbol', Text], ['StrNulInSymbolV1', NulPos]]
       ; \+ maplist(swi_valid_scalar, Codes)
       -> Out = ['Error', ['str:string->symbol', Text], ['StrMalformedUtf8V1', 0]]
       ; atom_string(Out, Text) )
    ; Out = ['Error', ['str:string->symbol', Text], 'expected a string'] ).

/* Exact match to src/str_natives.c:619-684 (str:string->number). */
'str:string->number'(Text, Out) :-
    ( string(Text)
    -> string_codes(Text, Codes),
       swi_parse_str_number(Codes, Text, Out)
    ; Out = ['Error', ['str:string->number', Text], 'expected a string'] ).

swi_parse_str_number(Codes, Text, Out) :-
    ( Codes = [0'-|Rest0] -> Sign = neg, Body = Rest0
    ; Codes = [0'+|Rest0] -> Sign = pos, Body = Rest0
    ; Sign = pos, Body = Codes ),
    swi_span_digits(Body, IntDigs, AfterInt),
    ( IntDigs \== [], AfterInt == []
    -> ( Sign == neg -> number_codes(Out, [0'-|IntDigs]) ; number_codes(Out, IntDigs) )
    ;  ( AfterInt = [0'.|AfterDot]
       -> HasDot = true, swi_span_digits(AfterDot, FracDigs, AfterFrac)
       ;  HasDot = false, FracDigs = [], AfterFrac = AfterInt ),
       ( (IntDigs \== [] ; FracDigs \== []),
         swi_parse_opt_exp(AfterFrac, ExpCodes, Trailing),
         Trailing == [],
         ( HasDot == true ; ExpCodes \== [] )
       -> ( IntDigs == [] -> NormInt = [0'0] ; NormInt = IntDigs ),
          ( HasDot == true
          -> ( FracDigs == [] -> NormFrac = [0'., 0'0] ; NormFrac = [0'.|FracDigs] )
          ;  NormFrac = [] ),
          ( Sign == neg -> NormSign = [0'-] ; NormSign = [] ),
          append([NormSign, NormInt, NormFrac, ExpCodes], FloatCodes),
          catch(
              ( number_codes(Val0, FloatCodes),
                Val is float(Val0),
                ( (Val =:= inf ; Val =:= -inf)
                -> Out = ['Error', ['str:string->number', Text], ['StrNumberOutOfRangeV1', 0]]
                ;  Out = Val ) ),
              error(Err, _),
              ( ( Err = evaluation_error(float_overflow)
                ; Err = syntax_error(float_overflow) )
              -> Out = ['Error', ['str:string->number', Text], ['StrNumberOutOfRangeV1', 0]]
              ;  Out = ['Error', ['str:string->number', Text], ['StrNotANumberV1', 0]] )
          )
       ;  Out = ['Error', ['str:string->number', Text], ['StrNotANumberV1', 0]] ) ).

swi_span_digits([D|Ds], [D|More], Rest) :-
    D >= 0'0, D =< 0'9, !,
    swi_span_digits(Ds, More, Rest).
swi_span_digits(Rest, [], Rest).

swi_parse_opt_exp([E|Rest0], [E|ExpRest], Trailing) :-
    ( E =:= 0'e ; E =:= 0'E ),
    ( Rest0 = [S|Rest1], (S =:= 0'+ ; S =:= 0'-)
    -> ExpSign = [S], RestDig = Rest1
    ;  ExpSign = [], RestDig = Rest0 ),
    swi_span_digits(RestDig, ExpDigs, Trailing),
    ExpDigs \== [], !,
    append(ExpSign, ExpDigs, ExpRest).
swi_parse_opt_exp(Rest, [], Rest).

'str:number->string'(Num, Out) :-
    ( number(Num) -> number_string(Num, Out)
    ; Out = ['Error', ['str:number->string', Num], 'expected a number'] ).

/* ---- json library (strict RFC-8259 matching src/library_json.c & native/json_direct_v1.c) ---- */

'json:parse'(Text, Out) :-
    ( Text = ['InvalidUtf8', _]
    -> Out = ['JsonFailureV1', 'JsonParseV1', 'JsonInvalidUtf8V1', ['json:parse', Text], "invalid UTF-8"]
    ; \+ string(Text)
    -> Out = ['JsonFailureV1', 'JsonParseV1', 'JsonBadArgumentV1', ['json:parse', Text], "expected one JSON text argument"]
    ; string_codes(Text, Codes),
      ( phrase((j_ws, j_value(Val), j_ws), Codes)
      -> Out = Val
      ;  Out = ['JsonFailureV1', 'JsonParseV1', 'JsonSyntaxRejectedV1', ['json:parse', Text], "invalid JSON"] ) ).

'json:get-all'(Obj, Key, Out) :-
    swi_json_lookup_all(Obj, Key, 'json:get-all', Indexed, Err),
    ( var(Err)
    -> swi_pairs_vals(Indexed, Matches),
       Out = ['JsonMatchesV1', Matches]
    ;  Out = Err ).

'json:get-first'(Obj, Key, Out) :-
    swi_json_lookup_all(Obj, Key, 'json:get-first', Indexed, Err),
    ( nonvar(Err) -> Out = Err
    ; Indexed = [Idx-V|_] -> Out = ['JsonFoundV1', Idx, V]
    ; Out = 'JsonMissingV1' ).

'json:get-last'(Obj, Key, Out) :-
    swi_json_lookup_all(Obj, Key, 'json:get-last', Indexed, Err),
    ( nonvar(Err) -> Out = Err
    ; Indexed \== [], last(Indexed, Idx-V) -> Out = ['JsonFoundV1', Idx, V]
    ; Out = 'JsonMissingV1' ).

'json:get'(Obj, Key, Out) :-
    swi_json_lookup_all(Obj, Key, 'json:get', Indexed, Err),
    ( nonvar(Err) -> Out = Err
    ; Indexed = [_-V|_] -> Out = V
    ; Out = 'JsonNull' ).

swi_pairs_vals([], []).
swi_pairs_vals([_-V|Rest], [V|More]) :- swi_pairs_vals(Rest, More).

'json:members'(Obj, Out) :-
    ( Obj = ['JsonObject', Pairs], is_list(Pairs)
    -> Out = ['JsonMembersV1', Pairs]
    ;  Out = ['JsonFailureV1', 'JsonMembersV1', 'JsonMalformedValueV1', ['json:members', Obj], "expected one JsonObject"] ).

swi_json_lookup_all(Obj, Key, FnName, Matches, Err) :-
    ( Obj = ['JsonObject', Pairs], is_list(Pairs), string(Key)
    -> ( swi_json_collect_pairs(Pairs, 0, Key, Matches)
       -> true
       ;  Err = ['JsonFailureV1', 'JsonLookupV1', 'JsonMalformedValueV1', [FnName, Obj, Key], "expected JsonPair with text key"] )
    ;  Err = ['JsonFailureV1', 'JsonLookupV1', 'JsonMalformedValueV1', [FnName, Obj, Key], "expected JSON object and text key"] ).

swi_json_collect_pairs([], _, _, []).
swi_json_collect_pairs([Pair|Rest], Idx, Key, Matches) :-
    Pair = ['JsonPair', K, V],
    string(K), !,
    ( K == Key -> Matches = [Idx-V|More] ; Matches = More ),
    Idx1 is Idx + 1,
    swi_json_collect_pairs(Rest, Idx1, Key, More).

/* RFC-8259 serializer matching src/library_json.c json_stringify. */
'json:stringify'(Val, Out) :-
    ( swi_json_emit(Val, Codes, [])
    -> string_codes(Out, Codes)
    ;  Out = ['JsonFailureV1', 'JsonStringifyV1', 'JsonMalformedValueV1', ['json:stringify', Val], "malformed JSON value"] ).

swi_json_emit('JsonNull') --> !, "null".
swi_json_emit(true) --> !, "true".
swi_json_emit(false) --> !, "false".
swi_json_emit(N) --> { integer(N), !, number_codes(N, Cs) }, swi_emit_codes(Cs).
swi_json_emit(F) -->
    { float(F), !, F =\= inf, F =\= -inf, F =:= F, number_codes(F, Cs) },
    swi_emit_codes(Cs).
swi_json_emit(S) --> { string(S), !, string_codes(S, Cs) }, [0'"], swi_json_emit_str(Cs), [0'"].
swi_json_emit(['JsonArray', Items]) --> { is_list(Items), ! }, [0'[], swi_json_emit_items(Items), [0']].
swi_json_emit(['JsonObject', Pairs]) --> { is_list(Pairs), ! }, [0'{], swi_json_emit_pairs(Pairs), [0'}].

swi_emit_codes([]) --> [].
swi_emit_codes([C|Cs]) --> [C], swi_emit_codes(Cs).

swi_json_emit_items([]) --> [].
swi_json_emit_items([X]) --> !, swi_json_emit(X).
swi_json_emit_items([X|Xs]) --> swi_json_emit(X), [0',], swi_json_emit_items(Xs).

swi_json_emit_pairs([]) --> [].
swi_json_emit_pairs([P]) --> !, swi_json_emit_pair(P).
swi_json_emit_pairs([P|Ps]) --> swi_json_emit_pair(P), [0',], swi_json_emit_pairs(Ps).

swi_json_emit_pair(['JsonPair', K, V]) -->
    { string(K), string_codes(K, KCs) },
    [0'"], swi_json_emit_str(KCs), [0'", 0':], swi_json_emit(V).

swi_json_emit_str([]) --> [].
swi_json_emit_str([0'"|Cs])  --> !, "\\\"", swi_json_emit_str(Cs).
swi_json_emit_str([0'\\|Cs]) --> !, "\\\\", swi_json_emit_str(Cs).
swi_json_emit_str([8|Cs])    --> !, "\\b", swi_json_emit_str(Cs).
swi_json_emit_str([12|Cs])   --> !, "\\f", swi_json_emit_str(Cs).
swi_json_emit_str([10|Cs])   --> !, "\\n", swi_json_emit_str(Cs).
swi_json_emit_str([13|Cs])   --> !, "\\r", swi_json_emit_str(Cs).
swi_json_emit_str([9|Cs])    --> !, "\\t", swi_json_emit_str(Cs).
swi_json_emit_str([C|Cs]) -->
    { swi_valid_scalar(C) },
    ( { C < 0x20 }
    -> { format(codes(Esc), '\\u~|~`0t~16r~4+', [C]) },
       swi_emit_codes(Esc)
    ;  [C] ),
    swi_json_emit_str(Cs).

/* RFC-8259 parser DCG */
j_ws --> [C], { C =:= 32 ; C =:= 9 ; C =:= 10 ; C =:= 13 }, !, j_ws.
j_ws --> [].

j_value(['JsonObject', Pairs]) --> [0'{], !, j_ws, j_object_pairs(Pairs).
j_value(['JsonArray', Items])  --> [0'[], !, j_ws, j_array_items(Items).
j_value(Str)                   --> [0'"], !, j_string_codes(Codes), { string_codes(Str, Codes) }.
j_value(true)                  --> "true", !.
j_value(false)                 --> "false", !.
j_value('JsonNull')            --> "null", !.
j_value(Num)                   --> j_number(Num).

j_object_pairs([]) --> [0'}], !.
j_object_pairs([Pair|Rest]) -->
    j_pair(Pair), j_ws, j_object_more(Rest).

j_object_more([]) --> [0'}], !.
j_object_more([Pair|Rest]) -->
    [0',], !, j_ws, j_pair(Pair), j_ws, j_object_more(Rest).

j_pair(['JsonPair', Key, Val]) -->
    [0'"], j_string_codes(KCodes), { string_codes(Key, KCodes) },
    j_ws, [0':], j_ws, j_value(Val).

j_array_items([]) --> [0']], !.
j_array_items([V|Rest]) -->
    j_value(V), j_ws, j_array_more(Rest).

j_array_more([]) --> [0']], !.
j_array_more([V|Rest]) -->
    [0',], !, j_ws, j_value(V), j_ws, j_array_more(Rest).

j_string_codes([]) --> [0'"], !.
j_string_codes(Codes) -->
    [0'\\], !, j_escape(Codes, Rest), j_string_codes(Rest).
j_string_codes([C|Rest]) -->
    [C], { C >= 0x20, C =\= 0'", C =\= 0'\\, C =< 0x10FFFF, (C < 0xD800 ; C > 0xDFFF) },
    j_string_codes(Rest).

j_escape([0'"|R], R)  --> [0'"], !.
j_escape([0'\\|R], R) --> [0'\\], !.
j_escape([0'/|R], R)  --> [0'/], !.
j_escape([8|R], R)    --> [0'b], !.
j_escape([12|R], R)   --> [0'f], !.
j_escape([10|R], R)   --> [0'n], !.
j_escape([13|R], R)   --> [0'r], !.
j_escape([9|R], R)    --> [0't], !.
j_escape([CP|R], R)   -->
    [0'u], j_hex4(H1),
    ( { H1 >= 0xD800, H1 =< 0xDBFF }
    -> [0'\\, 0'u], j_hex4(H2),
       { H2 >= 0xDC00, H2 =< 0xDFFF,
         CP is 0x10000 + ((H1 - 0xD800) << 10) + (H2 - 0xDC00) }
    ;  { (H1 < 0xD800 ; H1 > 0xDFFF), CP = H1 } ).

j_hex4(V) --> j_hex(A), j_hex(B), j_hex(C), j_hex(D),
    { V is (A << 12) \/ (B << 8) \/ (C << 4) \/ D }.

j_hex(V) --> [C],
    { ( C >= 0'0, C =< 0'9 -> V is C - 0'0
      ; C >= 0'a, C =< 0'f -> V is C - 0'a + 10
      ; C >= 0'A, C =< 0'F -> V is C - 0'A + 10 ) }.

j_number(Num) -->
    j_num_sign(S),
    j_num_int(I),
    j_num_frac(F, HasF),
    j_num_exp(E, HasE),
    { append([S, I, F, E], Codes),
      ( HasF == false, HasE == false
      -> number_codes(Num, Codes)
      ;  swi_all_zero_mantissa(I, F)
      -> ( S = [0'-|_] -> Num is -0.0 ; Num is 0.0 )
      ;  catch(
             ( number_codes(Num0, Codes), Num is float(Num0) ),
             error(Err, _),
             ( ( Err = evaluation_error(float_overflow)
               ; Err = syntax_error(float_overflow) )
             -> ( S = [0'-|_] -> Num is -inf ; Num is inf )
             ;  fail )
         ) ) }.

swi_all_zero_mantissa(I, F) :-
    swi_only_zeros(I),
    ( F == [] ; F = [0'.|Fs], swi_only_zeros(Fs) ).

swi_only_zeros([]).
swi_only_zeros([0'0|Ds]) :- swi_only_zeros(Ds).

j_num_sign([0'-]) --> [0'-], !.
j_num_sign([])    --> [].

j_num_int([0'0]) --> [0'0], !.
j_num_int([D|Ds]) --> [D], { D >= 0'1, D =< 0'9 }, j_digits0(Ds).

j_digits0([D|Ds]) --> [D], { D >= 0'0, D =< 0'9 }, !, j_digits0(Ds).
j_digits0([])     --> [].

j_num_frac([0'., D|Ds], true) --> [0'.], !, [D], { D >= 0'0, D =< 0'9 }, j_digits0(Ds).
j_num_frac([], false)         --> [].

j_num_exp([E|Rest], true) -->
    [E], { E =:= 0'e ; E =:= 0'E }, !,
    j_exp_sign(S), [D], { D >= 0'0, D =< 0'9 }, j_digits0(Ds),
    { append(S, [D|Ds], Rest) }.
j_num_exp([], false) --> [].

j_exp_sign([0'+]) --> [0'+], !.
j_exp_sign([0'-]) --> [0'-], !.
j_exp_sign([])    --> [].

/* ---- fs library (exact octet streaming matching src/library.c:5663-5756) ---- */

'fs:read-lines'(Path, Out) :-
    ( swi_text_string(Path, SPath)
    -> ( exists_directory(SPath)
       -> Out = ['Error', ['fs:read-lines', Path], "cannot read directory"]
       ;  catch(
              setup_call_cleanup(
                  open(SPath, read, In, [encoding(octet)]),
                  swi_read_octet_lines(In, 1, Out),
                  close(In)),
              Err,
              ( format(string(Msg), '~w', [Err]),
                Out = ['Error', ['fs:read-lines', Path], Msg] )) )
    ; Out = ['Error', ['fs:read-lines', Path], "expected filename"] ).

/* Exact match to src/library.c:5729-5750:
 * - Empty file => []
 * - Split ONLY on 0x0A ('\n'); never split on 0x00 (NUL) or interior 0x0D ('\r')
 * - Strip a single 0x0D ('\r') immediately preceding 0x0A or EOF
 * - Trailing '\n' does not add an extra empty line
 * - Strict RFC-3629 UTF-8 check per line; invalid lines become ['InvalidUtf8', LineNo] */
swi_read_octet_lines(In, LineNo, Lines) :-
    get_byte(In, B),
    ( B =:= -1
    -> Lines = []
    ;  swi_read_one_line(B, In, RevBytes, HitEof),
       ( RevBytes = [13|TrimRev] -> reverse(TrimRev, RawBytes) ; reverse(RevBytes, RawBytes) ),
       ( swi_strict_utf8(RawBytes, Codes)
       -> string_codes(Line, Codes)
       ;  Line = ['InvalidUtf8', LineNo] ),
       Lines = [Line|More],
       ( HitEof == true
       -> More = []
       ;  LineNo1 is LineNo + 1,
          swi_read_octet_lines(In, LineNo1, More) ) ).

swi_read_one_line(10, _, [], false) :- !.
swi_read_one_line(B, In, RevBytes, HitEof) :-
    get_byte(In, BNext),
    swi_read_one_line_acc(BNext, In, [B], RevBytes, HitEof).

/* Tail-recursive accumulator returning reversed line bytes. */
swi_read_one_line_acc(-1, _, Acc, Acc, true) :- !.
swi_read_one_line_acc(10, _, Acc, Acc, false) :- !.
swi_read_one_line_acc(B, In, Acc, Out, HitEof) :-
    get_byte(In, BNext),
    swi_read_one_line_acc(BNext, In, [B|Acc], Out, HitEof).

'fs:read-text'(Path, Out) :-
    ( swi_text_string(Path, SPath)
    -> ( exists_directory(SPath)
       -> Out = ['Error', ['fs:read-text', Path], "cannot read directory"]
       ;  catch(
              setup_call_cleanup(
                  open(SPath, read, In, [encoding(octet)]),
                  swi_read_all_octets(In, Bytes),
                  close(In)),
              Err,
              ( format(string(Msg), '~w', [Err]),
                Out = ['Error', ['fs:read-text', Path], Msg] )),
          ( var(Out)
          -> ( swi_strict_utf8(Bytes, Codes)
             -> string_codes(Out, Codes)
             ;  Out = ['Error', ['fs:read-text', Path], "invalid UTF-8"] )
          ;  true ) )
    ; Out = ['Error', ['fs:read-text', Path], "expected filename"] ).

swi_read_all_octets(In, Bytes) :-
    swi_read_all_octets_acc(In, [], Rev),
    reverse(Rev, Bytes).

swi_read_all_octets_acc(In, Acc, Out) :-
    get_byte(In, B),
    ( B =:= -1 -> Out = Acc ; swi_read_all_octets_acc(In, [B|Acc], Out) ).

'fs:exists'(Path, Out) :-
    ( swi_text_string(Path, SPath), (exists_file(SPath) ; exists_directory(SPath))
    -> Out = true
    ;  Out = false ).

'fs:write'(Path, Text, Out) :-
    ( swi_text_string(Path, SPath), swi_text_bytes(Text, Bytes)
    -> catch(
           ( setup_call_cleanup(
                 open(SPath, write, S, [encoding(octet)]),
                 maplist(put_byte(S), Bytes),
                 close(S)),
             Out = [] ),
           Err,
           ( format(string(Msg), '~w', [Err]),
             Out = ['Error', ['fs:write', Path, Text], Msg] ))
    ; Out = ['Error', ['fs:write', Path, Text], "expected filename and text"] ).

/* ---- system library ---- */

/* Override SWI-PeTTa's working_dir so wrapper scripts outside a repository
 * resolve relative imports and system:entry-directory against Dir. */
/* An isolated proof process can reclaim atoms and clauses on its
 * main thread. The general shim does not change the host's policy
 * on import. Collection itself remains enabled. */
'swi:foreground-gc'(true) :-
    ( current_prolog_flag(gc_thread, true)
    -> set_prolog_flag(gc_thread, false)
    ;  true
    ).

'swi:set-entry-dir'(Dir, true) :-
    swi_text_string(Dir, SDir),
    atom_string(ADir, SDir),
    retractall(working_dir(_)),
    asserta(working_dir(ADir)),
    'swi:mark-stdlib-loaded'(_).

'system:entry-directory'(Out) :-
    ( findall(D, working_dir(D), Ds), last(Ds, Raw)
    -> true
    ;  current_working_dir(Raw) ),
    swi_text_string(Raw, Out).

'system:exit'(Code, true) :-
    ( integer(Code) -> halt(Code) ; halt(1) ).

'system:read-line'(Out) :-
    get_code(user_input, C),
    ( C =:= -1
    -> Out = ""
    ;  swi_stdin_line(C, Rev),
       reverse(Rev, Codes),
       string_codes(Out, Codes) ).

swi_stdin_line(10, [10]) :- !.
swi_stdin_line(C, Out) :-
    swi_stdin_line_acc(user_input, [C], Out).

swi_stdin_line_acc(In, Acc, Out) :-
    get_code(In, C),
    ( C =:= -1 -> Out = Acc
    ; C =:= 10 -> Out = [10|Acc]
    ; swi_stdin_line_acc(In, [C|Acc], Out) ).

'system:write'(StreamName, Text, Out) :-
    ( (StreamName == stdout ; StreamName == stderr), string(Text)
    -> ( StreamName == stderr -> Stream = user_error ; Stream = user_output ),
       write(Stream, Text),
       flush_output(Stream),
       Out = []
    ; Out = ['Error', ['system:write', StreamName, Text], "expected stdout or stderr and a byte string"] ).

:- retractall(swi_shim_file(_)).
