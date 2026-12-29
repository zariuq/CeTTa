% Bounds apply to substitutions. A large ground query has no output
% slots. A generalized question must still satisfy the original goal.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.
:- multifile prolog:tripwire/2.
:- dynamic prolog:tripwire/2, seen/1.
:- table tree/1 as subgoal_abstract(1).
:- table branch/1 as answer_abstract(1).
:- table large/1 as answer_abstract(0).
:- table notified/1 as answer_abstract(1).
:- table layer/1, child/1, last_layer/1, left/1, right/1.
:- table outer/1, inner/1, joined/1, a/1, b/1, c/1.

tree(f(g(a))).
tree(f(h(b))).
tree(f(g(c))).
branch(short).
branch(f(g(leaf))).
branch(f(g(h(leaf)))).
large(f(g(x))).
notified(f(g(h(leaf)))).
layer(X) :- child(X).
child(X) :- last_layer(X).
last_layer(ok).
left(X) :- right(X).
left(ok).
right(X) :- left(X).
outer(X) :- inner(X).
inner(one).
joined(X) :- a(X).
a(X) :- b(X).
a(proof).
b(X) :- c(X).
c(X) :- a(X).

handler(Ref) :- assertz((prolog:tripwire(W,_) :- user:assertz(seen(W))),Ref).
law((catch(tree(f(g(_))),error(resource_error(tripwire(max_table_subgoal_size,user:tree(_))),_),
           C=caught),C==caught),ok,[ok]).
law((set_prolog_flag(max_table_subgoal_size_action,abstract),
     findall(Y,tree(f(g(Y))),Ys),msort(Ys,Sorted)),Sorted,[[a,c]]).
law(tree(f(g(z))),x,[]).
law(tree(f(h(X))),X,[b]).
law((current_table(tree(f(A)),_),var(A)),yes,[yes]).
law((catch(branch(_),error(resource_error(tripwire(max_table_answer_size,_)),_),C=caught),
     C==caught),ok,[ok]).
law((set_prolog_flag(max_table_answer_size_action,fail),findall(X,branch(X),Xs),msort(Xs,S)),
    S,[[short,f(g(leaf))]]).
law((abolish_table_subgoals(branch(_)),
     set_prolog_flag(max_table_answer_size_action,bounded_rationality),
     findall(x,(call_delays(branch(_),D),D==true),L)),L,[[x,x]]).
law((call_delays(branch(T),D),D\==true,T=f(g(Y)),D=user:branch(f(g(Z))),var(Y),Y==Z),yes,[yes]).
law((call_delays(large(V),D),V=f(Y),var(Y),D=user:large(f(Y))),ok,[ok]).
law(call_delays(large(f(g(x))),D),D,[true]).
law((set_prolog_flag(max_table_answer_size_action,error),
     setup_call_cleanup(handler(R),once(notified(_)),erase(R)),
     findall(W,retract(seen(W)),L)),L,[[max_table_answer_size]]).
law((set_prolog_flag(max_incomplete_subgoals,1),
     catch(layer(_),error(resource_error(tripwire(max_incomplete_subgoals,user:child(_))),_),C=caught),
     C==caught),ok,[ok]).
law((setup_call_cleanup(handler(R),once(outer(_)),erase(R)),
     findall(W,retract(seen(W)),L)),L,[[max_incomplete_subgoals]]).
law((set_prolog_flag(max_incomplete_subgoals,100),set_prolog_flag(max_scc_subgoals,1),
     layer(X)),X,[ok]).
law((catch(left(_),error(resource_error(tripwire(max_scc_subgoals,_)),_),C=caught),
     C==caught),ok,[ok]).
law((set_prolog_flag(max_scc_subgoals,2),left(X)),X,[ok]).
law((setup_call_cleanup(handler(R),once(joined(proof)),erase(R)),
     findall(W,retract(seen(W)),L)),L,[[max_scc_subgoals]]).
law(set_prolog_flag(max_scc_subgoals_action,fail),yes,raises(domain_error(restraint_action,fail))).
law(set_prolog_flag(max_table_answer_size,-1),yes,raises(domain_error(not_less_than_zero,-1))).

:- initialization((check_laws(table_sizes),halt),main).
