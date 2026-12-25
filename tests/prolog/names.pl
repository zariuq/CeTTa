% What is behind a name: its beginnings, the modules in which it is looked up,
% and the predicates that may have been meant by it.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

law(atom_prefix(abc, ab), x, [x]).
law(atom_prefix(abc, abc), x, [x]).
law(atom_prefix(abc, ''), x, [x]).
law(atom_prefix(abc, b), x, []).
law(atom_prefix(abc, P), P, ['', a, ab, abc]).
law(atom_prefix("abc", "ab"), x, [x]).
law(atom_prefix(1234, 12), x, [x]).
law(atom_prefix(1234, P), P, ['', '1', '12', '123', '1234']).
law(atom_prefix(_, a), x, raises(instantiation_error)).
law(atom_prefix(f(x), a), x, raises(type_error(atom, f(x)))).

law(default_module(user, M), M, [user, system]).
law(default_module(system, M), M, [system]).
law(default_module(user, system), x, [x]).
law(default_module(user, nosuch), x, []).
law(default_module(user, 1), x, []).
law(default_module(_, user), x, raises(instantiation_error)).
law(default_module(1, _), x, raises(type_error(module, 1))).
law(default_module("user", _), x, raises(type_error(module, "user"))).
law((add_import_module(names_c, names_a, start), findall(M, default_module(names_c, M), L), delete_import_module(names_c, names_a)),
    L, [[names_c, names_a, user, system, user, system]]).

my_pred(1).
my_pred(1, 2).
my_prde(3).
mypred(1).
myPred(1).
fooBar(2).
foo_bar(1).
existsFile(1).
file_exists(1).
'$hidden_one'(1).
hidden_one(1).
:- dynamic dyn_one/1.
names_a:there_one(1).
names_b:there_one(1).
names_b:my_pred(1).
names_b:'$there_too'(1).

% The predicate itself with its arguments, or else those that may have been
% meant, in the order of their modules, numbers of arguments and names.
law(dwim_predicate(my_pred(7), P), P, [user:my_pred(7)]).
law(dwim_predicate(dyn_one(_), P), P, [user:dyn_one(_)]).
law(dwim_predicate(atom_length(_, _), P), P, [user:atom_length(_, _)]).
law(dwim_predicate(my_pred, P), P, [user:myPred(_), user:my_prde(_), user:my_pred(_), user:mypred(_), user:my_pred(_, _)]).
law(dwim_predicate(my_perd(_), P), P, [user:my_pred(_), user:my_pred(_, _)]).
law(dwim_predicate(foobar(1), P), P, [user:fooBar(_), user:foo_bar(_)]).
law(dwim_predicate(fileExists(1), P), P, [system:exists_file(_), user:existsFile(_), user:file_exists(_)]).
law(dwim_predicate(atom_lenght(_, _), P), P, [system:atom_length(_, _)]).
law(dwim_predicate(apend(_, _, _), P), P, [system:append(_), user:append(_, _), user:append(_, _, _)]).
law(dwim_predicate(names_b:my_perd(_), P), P, [names_b:my_pred(_), user:my_pred(_), user:my_pred(_, _)]).
law(dwim_predicate(there_one(5), P), P, [names_a:there_one(5), names_b:there_one(5)]).
law(dwim_predicate(names_b:there_one(5), P), P, [names_b:there_one(5)]).
law(dwim_predicate(there_one(5, 6), P), P, []).
law(dwim_predicate('$there_too'(5), P), P, [names_b:'$there_too'(5)]).
law(dwim_predicate(hidden_onee(_), P), P, [user:hidden_one(_)]).
law(dwim_predicate('$hidden_onee'(_), P), P, []).
law((set_prolog_flag(access_level, system), findall(P, dwim_predicate('$hidden_onee'(_), P), L), set_prolog_flag(access_level, user)),
    L, [[user:'$hidden_one'(_)]]).
law(dwim_predicate(my_perd(_), my_pred(_)), x, []).
law(dwim_predicate(xyzzy(_), P), P, []).
law((member(G, [1, "my_pred", _:my_onw(_)]), dwim_predicate(G, P)), P, []).
law(dwim_predicate(_:my_pred(_), P), P, [names_b:my_pred(_)]).

:- initialization(( check_laws(names), halt )).
