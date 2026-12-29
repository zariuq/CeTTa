% Expansion can introduce a local conditional. Its commitment must
% stay inside the source call when the enclosing disjunction retries.
:- use_module(laws).
:- discontiguous goal_expansion/2.
goal_expansion(initial_name,final_name).
goal_expansion(if_ok(G),(G -> true)).
goal_expansion(soft_ok(G),(G *-> true)).
goal_expansion(indirect(G),if_ok(G)).

:- meta_predicate forward(0).
via_forward :- forward(initial_name).
forward(G) :- call(G).
final_name.
plain(initial_name).
via_plain :- plain(initial_name).
introduced(X) :- (if_ok(X=1); X=2).
nested(X) :- (indirect(X=1); X=2; X=3).
explicit(X) :- (X=1 -> true ; X=2).
soft(X) :- (soft_ok(X=1);X=2).
failed(X) :- (if_ok(fail);X=2).

law(via_forward,yes,[yes]).
law(via_plain,yes,[yes]).
law(clause(via_forward,G),G,[forward(final_name)]).
law(clause(via_plain,G),G,[plain(initial_name)]).
law(introduced(X),X,[1,2]).
law(nested(X),X,[1,2,3]).
law(explicit(X),X,[1]).
law(soft(X),X,[1]).
law(failed(X),X,[2]).
law(clause(introduced(X),Body),X-Body,[V-(((V=1->true),true);V=2)]).
law(expand_goal(if_ok(yes),G),G,[(yes->true)]).
law(expand_goal((if_ok(yes);no),G),G,[(((yes->true),true);no)]).
law(expand_goal((X;no),G),X-G,[V-(V;no)]).

:- initialization((check_laws(expanded_choices),halt),main).
