/* Assignment to the value of a key that the dict has. This is a module of its own, since a program
 * that contains an assignment is slower as a whole. Each clause shows the functor, so that only
 * dicts are terms that can change. */
:- module(system_dict_changes, [b_set_dict/3, nb_set_dict/3, nb_link_dict/3]).
:- autoload(library(error)).

b_set_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), setarg(Place, Dict, Value).
nb_set_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), nb_setarg(Place, Dict, Value).
nb_link_dict(Key, Dict, Value) :-
    present(Key, Dict, Place), functor(Dict, 'C\'dict\'', _), nb_linkarg(Place, Dict, Value).

present(Key, Dict, Place) :-
    system_dicts:must_be_dict(Dict), system_dicts:key(Key),
    ( system_dicts:place(Dict, Key, Found) -> Place = Found ; existence_error(key, Key, Dict) ).
