/* Themes. A theme says what colors classes of text have on a terminal. The flag
 * theme names the one that is used. */
:- module(system_themes, ['$theme'/1, '$current_theme'/1]).

:- multifile prolog:theme/1, prolog:theme_hook/1.

:- create_prolog_flag(theme, default, [type(atom), keep(true)]).

/* '$theme'(+Theme) comes before the flag theme gets this new value. The library
 * of the theme is loaded, if there is one, and the hooks are called. A hook that
 * throws a ball keeps the flag as it is. */
'$theme'(Theme) :-
    (   \+ prolog:theme(Theme),
        absolute_file_name(library(theme/Theme), File,
                           [file_type(prolog), access(read), file_errors(fail)])
    ->  load_files(File, [if(not_loaded)])
    ;   true
    ),
    forall(prolog:theme_hook(Theme), true).

/* '$current_theme'(-Theme): if the flag says default, it is the theme that was
 * loaded first. */
'$current_theme'(Theme) :-
    current_prolog_flag(theme, Theme0),
    (   Theme0 == default, prolog:theme(Loaded) -> Theme1 = Loaded ; Theme1 = Theme0   ),
    Theme = Theme1.
