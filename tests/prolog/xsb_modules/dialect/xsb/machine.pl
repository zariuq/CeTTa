:- module(xsb_machine, [abolish_table_info/0, close_open_tables/1, xwam_state/2, install_verify_attribute_handler/4,
                        install_attribute_portray_hook/3, attv_unify/2, conset/2, conget/2, gc_heap/0, trimcore/0,
                        term_type/2, parsort/4, slash/1, str_cat/3]).
:- meta_predicate install_verify_attribute_handler(+,-,-,:), install_attribute_portray_hook(+,-,:).
% What the tests want of XSB's module of that name.
abolish_table_info.
close_open_tables(_).
xwam_state(2, Conditions) :- '$condition_count'(Conditions).
install_verify_attribute_handler(Module, Value, Target, Goal) :- assertz((Module:attr_unify_hook(Value, Target) :- Goal)).
install_attribute_portray_hook(Module, Value, Goal) :- assertz((Module:attr_portray_hook(Value, _) :- Goal)).
attv_unify(X, Y) :- ( attvar(X) -> term_attvars(X, Vars), maplist(plain, Vars) ; true ), X = Y.
plain(V) :- put_attrs(V, []).
conset(Key, Value) :- nb_setval(Key, Value).
conget(Key, Value) :- nb_getval(Key, Value).
gc_heap :- garbage_collect.
trimcore :- trim_stacks.
term_type(T, N) :- ( attvar(T) -> N = 7 ; var(T) -> N = 0 ; integer(T) -> N = 2 ; float(T) -> N = 6 ; atom(T) -> N = 5 ; T = [_|_] -> N = 3 ; compound(T) -> N = 1 ).
parsort(List, asc, Dup, Sorted) :- !, ( Dup == 0 -> msort(List, Sorted) ; sort(List, Sorted) ).
parsort(List, desc, Dup, Sorted) :- !, ( Dup == 0 -> sort(0, @>=, List, Sorted) ; sort(0, @>, List, Sorted) ).
slash(_).
str_cat(A, B, C) :- atom_concat(A, B, C).
