% Colours and other attributes of text, as sequences for a terminal and in what
% is written to one.
:- use_module(laws).
:- use_module(library(ansi_term)).
:- discontiguous law/3.
:- set_prolog_flag(color_term, true).
:- set_prolog_flag(hyperlink_term, false).

law(ansi_sgr(bold, S), S, ["\e[1m"]).
law(ansi_sgr([bold, fg(red)], S), S, ["\e[1;31m"]).
law(ansi_sgr([bold, [fg(red), [underline]], bg(blue)], S), S, ["\e[1;31;4;44m"]).
law(ansi_sgr([[bold]], S), S, ["\e[1m"]).
law(ansi_sgr([[], bold], S), S, ["\e[1m"]).
law(ansi_sgr([], S), S, [""]).
law(ansi_sgr(fg('#ff000a'), S), S, ["\e[38;2;255;0;10m"]).
law(ansi_sgr(bg("#f0a"), S), S, ["\e[48;2;255;0;170m"]).
law(ansi_sgr(fg(1, 2, 3), S), S, ["\e[38;2;1;2;3m"]).
law(ansi_sgr(fg8(3), S), S, ["\e[38;5;3m"]).
law(ansi_sgr(hbg(green), S), S, ["\e[102m"]).
law(ansi_sgr([href(x), bold], S), S, ["\e[1m"]).
law(ansi_sgr(message(error), S), S, ["\e[1;31m"]).
law(ansi_sgr(comment, S), S, ["\e[32m"]).
law((set_prolog_flag(color_term, false), ansi_sgr(bold, S), set_prolog_flag(color_term, true)), S, [""]).
law(ansi_sgr(nosuch, _), x, raises(domain_error(sgr_code, nosuch))).
law(ansi_sgr([bold, [nosuch]], _), x, raises(domain_error(sgr_code, nosuch))).
law(ansi_sgr([bold|nosuch], _), x, raises(domain_error(sgr_code, nosuch))).
law(ansi_sgr([message(error), bold], _), x, raises(domain_error(sgr_code, message(error)))).
law(ansi_sgr([href(x), bold, href(y)], _), x, raises(domain_error(sgr_code, href(y)))).
law(ansi_sgr(fg(256, 0, 0), _), x, raises(domain_error(sgr_code, fg(256, 0, 0)))).
law(ansi_sgr([bold|_], _), x, raises(instantiation_error)).

% What a terminal gets, and the column after it.
on_a_terminal(Goal, Text) :- with_output_to(string(Text), ( set_stream(current_output, tty(true)), Goal )).
law(on_a_terminal(ansi_format([[bold], fg(red)], "~w", [x]), T), T, ["\e[1;31mx\e[0m"]).
law(on_a_terminal(ansi_format([], "~w", [x]), T), T, ["x"]).
law(on_a_terminal(ansi_format([bold|nosuch], "x", []), _), x, raises(domain_error(sgr_code, nosuch))).
law(on_a_terminal(( ansi_format(bold, "abc", []), line_position(current_output, C) ), _), C, [3]).
law(with_output_to(string(T), ansi_format([[bold], fg(red)], "~w", [x])), T, ["x"]).
linked(Goal, Text) :-
    current_prolog_flag(hyperlink_term, Old),
    setup_call_cleanup(set_prolog_flag(hyperlink_term, true), on_a_terminal(Goal, Text),
                       set_prolog_flag(hyperlink_term, Old)).
law(linked(ansi_format([bold, href('http://x.y/z')], "ab", []), T), T,
    ["\e[1m\e]8;;http://x.y/z\e\\ab\e]8;;\e\\\e[0m"]).
law(linked(ansi_hyperlink(current_output, 'http://x.y/z', "ab"), T), T, ["\e]8;;http://x.y/z\e\\ab\e]8;;\e\\"]).
law(on_a_terminal(ansi_hyperlink(current_output, 'http://x.y/z', "ab"), T), T, ["ab"]).

% Only a terminal can say what its colors look like.
law(( stream_property(user_input, tty(true)) -> true ; \+ ansi_get_color(background, _) ), x, [x]).
law(( stream_property(user_input, tty(true)) -> true ; \+ ansi_get_color(nosuch, _) ), x, [x]).

% Classes that a program colors. What message_property/2 says comes first, also
% for a single attribute and a list. Then comes what holds for any theme.
:- multifile user:message_property/2, prolog:console_color/2, prolog:console_color/3,
             prolog:theme/1, prolog:theme_base/2.
user:message_property(leaf, color(fg(green))).
user:message_property(stem, color([bold, fg(green)])).
user:message_property(italic, color(underline)).
user:message_property([crossed_out], color(faint)).
user:message_property(root, color(leaf)).
user:message_property(stone, color([])).
user:message_property(message(twig), color(fg(cyan))).
user:message_property(sky, color([bg(blue)])).
user:message_property(fog, color(bg(white))).
prolog:console_color(leaf, fg(red)).
prolog:console_color(bark, fg(yellow)).
prolog:console_color(message(moss), fg(green)).
prolog:console_color(negative, faint).
prolog:console_color([negative], conceal).
prolog:console_color(sea, bark, fg(blue)).
prolog:console_color(sea, wave, fg(blue)).
prolog:console_color(lake, wave, fg(cyan)).
prolog:console_color(lake, shore, fg(yellow)).
law(ansi_sgr(leaf, S), S, ["\e[32m"]).
law(ansi_sgr(stem, S), S, ["\e[1;32m"]).
law(ansi_sgr(italic, S), S, ["\e[4m"]).
law(ansi_sgr([italic], S), S, ["\e[3m"]).
law(ansi_sgr([crossed_out], S), S, ["\e[2m"]).
law(ansi_sgr(stone, S), S, [""]).
law(ansi_sgr(root, _), x, raises(domain_error(sgr_code, leaf))).
law(ansi_sgr([leaf], _), x, raises(domain_error(sgr_code, leaf))).
law(ansi_sgr(bark, S), S, ["\e[33m"]).
law((member(A, [negative, [negative], [negative, negative]]), ansi_sgr(A, S)), S, ["\e[2m", "\e[8m", "\e[7;7m"]).
law(on_a_terminal(ansi_format(leaf, "a", []), T), T, ["\e[32ma\e[0m"]).

% The theme in use is the one of the flag. If the flag says default it is the
% theme that was loaded first. A theme may vary another one.
prolog:theme(sea).
prolog:theme(lake).
prolog:theme_base(pond, lake).
with_theme(Theme, Goal) :-
    current_prolog_flag(theme, Old),
    setup_call_cleanup(set_prolog_flag(theme, Theme), once(Goal), set_prolog_flag(theme, Old)).
law(with_theme(default, ansi_sgr(wave, S)), S, ["\e[34m"]).
law(with_theme(lake, ansi_sgr(wave, S)), S, ["\e[36m"]).
law(with_theme(lake, ansi_sgr(bark, S)), S, ["\e[33m"]).
law(with_theme(pond, ansi_sgr(shore, S)), S, ["\e[33m"]).
law(with_theme(pond, ansi_sgr(comment, S)), S, ["\e[32m"]).
law(with_theme(nosuch, ansi_sgr(wave, _)), x, raises(domain_error(sgr_code, wave))).
law(set_prolog_flag(theme, 1), x, raises(type_error(atom, 1))).

% The colors that a class has by itself.
law((member(K, [user, library(x), module(x), built_in, iso, foreign, undefined]), ansi_sgr(predicate(K), S)), S,
    ["\e[3;39m", "\e[3;32m", "\e[3;32m", "\e[3;36m", "\e[3;36m", "\e[3;36m", "\e[3;31m"]).
law(ansi_sgr(predicate(nosuch), _), x, raises(domain_error(sgr_code, predicate(nosuch)))).
law(ansi_sgr(message(answer(odd)), S), S, [""]).
law((member(C, [prompt, var, truth(false), goal(a, b), informational, debug(x)]), ansi_sgr(message(C), S)), S,
    ["\e[1m", "\e[31m", "\e[1;31m", "", "\e[32m", "\e[34m"]).
law(ansi_sgr(message(silent), _), x, raises(domain_error(sgr_code, message(silent)))).
law(ansi_sgr(debug(_), _), x, raises(domain_error(sgr_code, debug(_)))).
law((member(C, [prompt, input, answer(odd), binding(name), truth(false), frame(level), port(redo)]), ansi_sgr(C, S)), S,
    ["\e[1m", "", "", "\e[1m", "\e[1;31m", "\e[1m", "\e[1;33m"]).

% The lines of a message have the color of their kind, or that of the class
% message(Kind). A background that stands in a list fills the lines.
lines(Kind, Text) :- on_a_terminal(print_message_lines(current_output, kind(Kind), ['a'-[], nl, 'b'-[], nl]), Text).
law(lines(leaf, T), T, ["\e[32ma\nb\n\e[0m"]).
law(lines(twig, T), T, ["\e[36ma\nb\n\e[0m"]).
law(lines(moss, T), T, ["\e[32ma\nb\n\e[0m"]).
law(lines(bark, T), T, ["a\nb\n"]).
law(lines(stone, T), T, ["a\nb\n"]).
law(lines(root, T), T, ["a\nb\n"]).
law(lines(sky, T), T, ["\e[44ma\e[K\nb\e[K\n\e[0m"]).
law(lines(fog, T), T, ["\e[47ma\nb\n\e[0m"]).

:- initialization(( check_laws(colours), halt )).
