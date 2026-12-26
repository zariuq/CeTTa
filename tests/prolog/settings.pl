:- use_module(laws).
:- use_module(library(settings)).
:- use_module(library(broadcast)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Settings of a program: declared with a type and a default, changed, saved and loaded. */
:- setenv('SETTINGS_TEXT', abc), setenv('SETTINGS_NUMBER', '12'), unsetenv('SETTINGS_NONE').
:- setting(version, atom, '1.0', 'Current version').
:- setting(timeout, number, 20, 'Timeout in seconds').
:- setting(ratio, float, 1/4, 'A quotient').
:- setting(count, integer, 3*4, 'A product').
:- setting(flag, boolean, true, 'A truth value').
:- setting(names, list(atom), [a, b], "Some names").
:- setting(kind, oneof([a, b]), a, 'One of two').
:- setting(any, any, f(x), 'Anything').
:- setting(settings_m:other, atom, x, 'In another module').

/* Every change is told to who listens. */
:- dynamic heard/1.
:- listen(settings(changed(N, Old, New)), assertz(heard(changed(N, Old, New)))).
events(Es) :- findall(E, retract(heard(E)), Es).
fresh :- forall(setting(M:N, _), restore_setting(M:N)), retractall(heard(_)).

law(( setting(N, V), N \== unknown ), N=V,
    [version='1.0', timeout=20, ratio=0.25, count=12, flag=true, names=[a, b], kind=a, any=f(x)]).
law(setting(settings_m:N, V), N=V, [other=x]).
law(( member(S, [version, user:version, settings_m:other]), setting(S, V) ), S=V,
    [version='1.0', user:version='1.0', settings_m:other=x]).
law(( member(S, [nope, settings_m:version, 1, "version", f(x)]),
     catch(setting(S, _), error(E, _), true) ), E,
    [existence_error(setting, user:nope), existence_error(setting, settings_m:version),
     existence_error(setting, user:1), existence_error(setting, user:"version"),
     existence_error(setting, user:f(x))]).
law(( member(V, ['1.0', x]), ( setting(version, V) -> R = yes ; R = no ) ), V-R, ['1.0'-yes, x-no]).
law(( member(S, [version, nope, settings_m:other, settings_m:_, _:other, 1]),
     findall(S, current_setting(S), Ss) ), Ss,
    [[version], [], [settings_m:other], [settings_m:other], [settings_m:other], []]).
law(( member(S, [user:version, user:ratio, settings_m:other]),
     findall(P, ( setting_property(S, P), P \= source(_) ), Ps) ), Ps,
    [[type(atom), default('1.0'), comment('Current version')],
     [type(float), default(0.25), comment('A quotient')],
     [type(atom), default(x), comment('In another module')]]).
law(( setting_property(user:names, source(F:L)), file_base_name(F, B) ), B-L, ['settings.pl'-15]).
law(( setting_property(S, type(list(T))) ), S-T, [(user:names)-atom]).
law(( member(S-P, [version-type(_), (user:nope)-type(_), (user:version)-foo,
     (user:version)-type(integer)]), ( setting_property(S, P) -> R = yes ; R = no ) ), R,
    [no, no, no, no]).
law(setting(late, atom, x, 'No directive'), x,
    raises(context_error(nodirective, setting(user:late, atom, x, 'No directive')))).
law(( member(G, [setting(version, _), setting_property(user:version, type(_)), current_setting(version),
     set_setting(version, '1.0'), restore_setting(version)]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x]).

/* A changed value. */
law(( fresh, set_setting(version, '2.0'), setting(version, A), set_setting(version, '2.0'),
     set_setting(version, '1.0'), events(Es) ), A-Es,
    ['2.0'-[changed(user:version, '1.0', '2.0'), changed(user:version, '2.0', '1.0')]]).
law(( fresh, set_setting(count, 5), restore_setting(count), restore_setting(count), setting(count, V),
     events(Es) ), V-Es, [12-[changed(user:count, 12, 5), changed(user:count, 5, 12)]]).
law(( fresh, set_setting(settings_m:other, y), setting(settings_m:other, V), events(Es) ), V-Es,
    [y-[changed(settings_m:other, x, y)]]).
law(( fresh, member(S-V, [version-"s", version-1, version-_, timeout-a, timeout-(1+2), ratio-1,
     ratio-(1/2), count-1.5, flag-yes, names-a, names-[1], names-[_], kind-c, nope-1,
     (settings_m:version)-x, 1-x, _-x]), catch(set_setting(S, V), error(E, _), true) ), E,
    [type_error(atom, "s"), type_error(atom, 1), instantiation_error, type_error(number, a),
     type_error(number, 1+2), type_error(float, 1), type_error(float, 1/2), type_error(integer, 1.5),
     type_error(boolean, yes), type_error(list(atom), a), type_error(atom, 1), instantiation_error,
     type_error(oneof([a, b]), c), existence_error(setting, nope), existence_error(setting, version),
     type_error(atom, 1), instantiation_error]).
law(( fresh, set_setting(names, []), set_setting(any, g(_)), setting(any, V), events(Es) ), V-Es,
    [g(_)-[changed(user:names, [a, b], []), changed(user:any, f(x), g(_))]]).
law(( fresh, restore_setting(nope), member(S, [_, 1]),
     catch(restore_setting(S), error(E, _), true) ), E, [instantiation_error, type_error(atom, 1)]).
law(( fresh, set_setting(version, '7'), set_setting_default(version, '1.5'), setting(version, A),
     set_setting(version, '8'), restore_setting(version), setting(version, B),
     setting_property(user:version, default(C)), set_setting_default(version, '1.0'),
     setting(version, D), events(Es) ), [A, B, C, D, Es],
    [['1.5', '1.5', '1.5', '1.0', [changed(user:version, '1.0', '7'), changed(user:version, '1.5', '8'),
     changed(user:version, '8', '1.5')]]]).
law(( fresh, set_setting_default(ratio, 1/8), setting(ratio, A), set_setting_default(ratio, 0.25) ), A,
    [0.125]).
law(( member(S, [nope, _, 1]), catch(set_setting_default(S, a), error(E, _), true) ), E,
    [existence_error(setting, user:nope), instantiation_error, type_error(atom, 1)]).

/* Defaults. A text is loaded that declares one setting. */
declared(Type, Default, Value) :-
    gensym(settings_text, M), format(string(D), ":- setting(s, ~q, ~q, 'C').\n", [Type, Default]),
    module_text(M, D), setting(M:s, Value).
module_text(Module, Text) :-
    format(string(T), ":- module(~q, []).\n:- use_module(library(settings)).\n~w", [Module, Text]),
    setup_call_cleanup(open_string(T, S), load_files(Module, [stream(S), silent(true)]), close(S)).
law(( member(T-D, [atom-a+b, atom-a+1+'/x', atom-env('SETTINGS_TEXT'), atom-env('SETTINGS_TEXT')+'/x',
     atom-env('SETTINGS_NONE', d), integer-env('SETTINGS_NUMBER'), integer-env('SETTINGS_NUMBER')*2,
     integer-env('SETTINGS_NONE', 80)+1, integer-7/2, float-1+2, float-env('SETTINGS_NUMBER'),
     nonneg-(2-1), between(1, 10)-2+3, between(1.0, 2.0)-3/2,
     list(integer)-[1+2, env('SETTINGS_NUMBER')], list-[1+2], any-1+2, any-env('SETTINGS_TEXT'),
     number-env('SETTINGS_NUMBER'), callable-a+b]), declared(T, D, V) ), T-V,
    [atom-abc, atom-d, integer-12, integer-24, integer-4, float-12.0, nonneg-1, between(1.0, 2.0)-1.5,
     list(integer)-[3, 12], list-[1+2], any-abc, number-12]).

/* A text that somebody typed or that the environment has. */
law(( member(T-X, [atom-'1', atom-"abc", integer-'12', integer-'1.5', integer-'1+2', integer-'0x10',
     float-'1/4', float-pi, number-'1r3', number-'1+2', boolean-true, boolean-on, list-'[a, b]', list-a,
     list(atom)-'[a, 1]', list(integer)-'[1, 2]', any-'f(X, Y, X)', oneof([a, b])-a, oneof([a, b])-c,
     nonneg-'-1', between(1, 3)-'2', between(1, 3)-'4', foo-a, text-abc, string-abc, any-'f(']),
     catch(convert_setting_text(T, X, V), error(E, _), V = E) ), V,
    ['1', type_error(atom, "abc"), 12, 2, 3, 16, 0.25, 3.141592653589793, 1r3, type_error(number, 1+2),
     true, type_error(boolean, on), [a, b], type_error(list, a), type_error(atom, 1), [1, 2],
     f(A, _, A), a, type_error(oneof([a, b]), c), type_error(nonneg, -1), 2,
     type_error(between(1, 3), 4), existence_error(type, foo), abc, type_error(string, abc),
     syntax_error(end_of_clause)]).

/* Files. Without a file that was loaded there is none to save to, and nothing to save without a change.
 * The first file that is loaded is the one, whether it exists or not. */
lines(File, Ls) :-
    (   exists_file(File)
    ->  text_of(File, S), split_string(S, "\n", "", Ls0),
        include([L]>>sub_string(L, 0, _, _, "setting"), Ls0, Ls)
    ;   Ls = none
    ).
law(( save_settings, set_setting(count, 5), catch(save_settings, error(E, _), true) ), E,
    raises(context_error(settings, no_default_file))).
law(( fresh, tmp_file(settings, F), tmp_file(settings, G), load_settings(F), load_settings(G),
     set_setting(count, 6), save_settings, lines(F, A), lines(G, B), set_setting(count, 7),
     save_settings(G), lines(F, C), lines(G, D), save_settings, lines(F, H), delete_file(F),
     save_settings, lines(F, I), restore_setting(count), save_settings, lines(F, J), load_settings(G),
     save_settings, lines(F, K), delete_file(F), delete_file(G) ), [A, B, C, D, H, I, J, K],
    [[["setting(user:count, 6)."], none, ["setting(user:count, 6)."], ["setting(user:count, 7)."],
     ["setting(user:count, 7)."], ["setting(user:count, 7)."], [], ["setting(user:count, 7)."]]]).

/* What differs from the defaults is saved, with its comment. */
text_of(File, S) :- setup_call_cleanup(open(File, read, In), read_string(In, _, S), close(In)).
file_with(Text, File) :-
    tmp_file(settings, File), setup_call_cleanup(open(File, write, S), write(S, Text), close(S)).
law(( fresh, tmp_file(settings, F), save_settings(F), text_of(F, S0),
     split_string(S0, "\n", "", [A, B|Ls]), sub_string(B, 0, 10, _, C), delete_file(F) ), [A, C, Ls],
    [["/*  Saved settings", "    Date: ", ["*/", "", ""]]]).
law(( fresh, tmp_file(settings, F), set_setting(version, 'don''t'),
     set_setting(settings_m:other, 'A b'), set_setting(any, g("s", 'B', [1.5|x], a+b)),
     save_settings(F), text_of(F, S0), split_string(S0, "\n", "", [_, _|Ls]), delete_file(F) ), Ls,
    [["*/", "", "", "%\tCurrent version", "setting(user:version, 'don\\'t').", "", "%\tAnything",
     "setting(user:any, g(\"s\",'B',[1.5|x],a+b)).", "", "%\tIn another module",
     "setting(settings_m:other, 'A b').", ""]]).
law(( fresh, tmp_file(settings, F), set_setting(version, new), set_setting(any, f(X, Y, X)),
     set_setting(ratio, 0.1), set_setting(names, []), save_settings(F), fresh, load_settings(F),
     delete_file(F), findall(N=V, ( member(N, [version, any, ratio, names, count]), setting(N, V) ),
     Vs), events(Es), Y = Y ), Vs-Es,
    [[version=new, any=f(A, _, A), ratio=0.1, names=[], count=12]-[changed(user:version, '1.0', new),
     changed(user:ratio, 0.25, 0.1), changed(user:names, [a, b], []),
     changed(user:any, f(x), f(B, _, B))]]).
law(( fresh, member(F, ['/no/such/directory/file', _]), catch(save_settings(F), error(E, _), true) ), E,
    [existence_error(source_sink, '/no/such/directory/file'), instantiation_error]).
law(( load_settings('/no/such/directory/file'), load_settings(no_such_alias(file)) ), x, [x]).
law(load_settings(_), x, raises(instantiation_error)).

/* What is no setting, or has a wrong value, is reported with its place, and the rest is loaded. */
:- dynamic told/3, telling/0.
:- multifile user:message_hook/3.
user:message_hook(T, K, _) :-
    telling, ( T = error(E, _) -> true ; E = T ), ( source_location(_, L) -> true ; L = none ),
    assertz(told(K, E, L)).
reported(G, Es) :-
    setup_call_cleanup(assertz(telling), ignore(G), retractall(telling)),
    findall(K-E-L, ( retract(told(K, E, L)), K \== silent ), Es).
wrong_settings("
setting(user:version, 4).
setting(user:count, 1+2).

foo(bar).
setting(version, '3').
setting(user:names, [1]).
setting(user:kind, b).
").
law(( fresh, wrong_settings(T), file_with(T, F), reported(load_settings(F), Es), delete_file(F),
     setting(kind, V), setting(version, W) ), [V, W, Es],
    [[b, '1.0', [warning-type_error(atom, 4)-2, warning-type_error(integer, 1+2)-3,
     warning-type_error(setting, foo(bar))-5, warning-type_error(setting, setting(version, '3'))-6,
     warning-type_error(atom, 1)-7]]]).
law(( fresh,
     file_with("setting(user:count, 5).\nsetting(user:count, 6).\nsetting(user:version, '1.0').\n", F),
     load_settings(F), delete_file(F), setting(count, V), events(Es) ), V-Es,
    [6-[changed(user:count, 12, 5), changed(user:count, 12, 6)]]).

/* A value may come before its declaration. */
law(( fresh, file_with("setting(settings_early:s, 7).\nsetting(user:count, 7).\n", F),
     load_settings(F, [undefined(load)]), delete_file(F), setting(count, A),
     catch(setting(settings_early:s, _), error(E, _), true),
     module_text(settings_early, ":- setting(s, integer, 1, 'C').\n"), setting(settings_early:s, B),
     restore_setting(settings_early:s), setting(settings_early:s, C) ), [A, E, B, C], [[7, _, 7, 1]]).

/* A second declaration says the same, or it is refused. */
second(Name, Text, R) :- reported(module_text(Name, Text), R0), findall(E, member(_-E-_, R0), R).
law(( second(settings_a, ":- setting(settings_x:s, integer, 1, 'A').\n", A),
     second(settings_b, ":- setting(settings_x:s, integer, 1, 'B').\n", B), setting(settings_x:s, V),
     once(setting_property(settings_x:s, comment(C))) ), [A, B, V, C], [[[], [], 1, 'A']]).

/* A table of settings. */
law(( fresh, set_setting(settings_m:other, 'A b'), with_output_to(string(S), list_settings(settings_m)),
     split_string(S, "\n", "=", Ls) ), Ls,
    [["", "Name                      Value (*=modified) Comment", "",
     "settings_m:other          'A b'*         In another module", ""]]).
law(( fresh, set_setting(version, '2.0'), with_output_to(string(S), list_settings(user)),
     split_string(S, "\n", "", Ls), member(L, Ls),
     ( sub_string(L, 0, _, _, "user:version") ; sub_string(L, 0, _, _, "user:ratio") ) ), L,
    ["user:version              '2.0'*         Current version",
     "user:ratio                0.25           A quotient"]).
law(( with_output_to(string(S), list_settings(no_such_module)), string_length(S, N) ), N, [199]).

:- initialization(( check_laws(settings), halt )).
