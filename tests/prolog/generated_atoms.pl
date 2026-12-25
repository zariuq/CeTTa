% gensym/2: atoms with a number at the end.
:- use_module(laws).
:- use_module(library(gensym)).

law((gensym(plum, A), gensym(plum, B), gensym(pear, C), gensym(plum, D)), [A, B, C, D], [[plum1, plum2, pear1, plum3]]).
law((gensym(plum, _), reset_gensym(plum), gensym(plum, A), gensym(pear, B)), [A, B], [[plum1, pear2]]).
law((gensym(fig, _), gensym(date, _), reset_gensym, gensym(fig, A), gensym(date, B), gensym(plum, C)), [A, B, C], [[fig1, date1, plum1]]).
law((gensym("lime", A), gensym(lime, B), gensym(7, C), gensym(7, D), gensym('', E), gensym('a b', F)), [A, B, C, D, E, F],
    [[lime1, lime2, '71', '72', '1', 'a b1']]).
law((gensym(1.5, A), atom(A)), A, ['1.51']).

% The counter is the flag $gs_BASE. A program may look at it and put it back.
law((gensym(kiwi, _), flag('$gs_kiwi', N, N)), N, [1]).
law((flag('$gs_kiwi', Old, Old), gensym(kiwi, _), gensym(kiwi, _), flag('$gs_kiwi', _, Old), gensym(kiwi, A)), A, [kiwi2]).
law((flag('$gs_mango', _, 41), gensym(mango, A)), A, [mango42]).
law((gensym(kiwi, _), current_flag(F), F == '$gs_kiwi'), F, ['$gs_kiwi']).
law((reset_gensym(kiwi), flag('$gs_kiwi', N, N)), N, [0]).
law((flag(own, _, 3), gensym(kiwi, _), reset_gensym, flag(own, N, N)), N, [3]).

% A number that was given is not given again when the program goes back.
law((member(_, [a, b, c]), gensym(back, A)), A, [back1, back2, back3]).
law((\+ (gensym(back, _), fail), gensym(back, A)), A, [back5]).

law(gensym(_, _), x, raises(instantiation_error)).
law(reset_gensym(_), x, raises(instantiation_error)).
law((gensym(back, other) -> R = yes ; R = no), R, [no]).
law((forall(between(1, 20000, _), gensym(many, _)), gensym(many, A)), A, [many20001]).

:- initialization(( check_laws(generated_atoms), halt )).
