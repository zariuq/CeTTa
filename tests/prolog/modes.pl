% Declarations select indexable inputs. Arguments are still matched
% in the declared output positions, even on a call that supplies them.
:- use_module(laws).
:- discontiguous law/3.
:- mode(shape(?, -)).
shape(_,[]).
shape(_,[_|_]).
ordinary(_,[]).
ordinary(_,[_|_]).
:- mode((point(+, -, ?),identity(?))).
point(a,b,0).
point(a,c,1).
identity(X) :- X = a.
:- mode(no_args).
no_args.
:- mode(local_modes:inside(-)).
local_modes:inside(known).

law(predicate_property(shape(_,_),mode(M)),M,[shape(?,-)]).
law(predicate_property(point(_,_,_),mode(M)),M,[point(+,-,?)]).
law(predicate_property(identity(_),mode(M)),M,[identity(?)]).
law(predicate_property(no_args,mode(M)),M,[no_args]).
law(predicate_property(shape(_,_),primary_index(I)),I,[]).
law(predicate_property(ordinary(_,_),primary_index(I)),I,[2]).
law(predicate_property(point(_,_,_),primary_index(I)),I,[3]).
law(predicate_property(no_args,primary_index(I)),I,[]).
law(predicate_property(local_modes:inside(_),mode(M)),M,[inside(-)]).
law(predicate_property(ordinary(_,_),mode(_)),yes,[]).
law(predicate_property(mode(_),transparent),ok,[ok]).
law(predicate_property(mode(_),meta_predicate(_)),ok,[]).
law(current_op(_,_,mode),ok,[]).
law((call_cleanup(shape(x,[]),D=true),var(D)),ok,[ok]).
law((call_cleanup(ordinary(x,[]),D=true),D==true),ok,[ok]).
law((call_cleanup(point(a,b,0),D=true),D==true),ok,[ok]).
law(shape(x,X),X,[[],[_|_]]).
law(shape(x,q),x,[]).
law(mode(_),yes,raises(instantiation_error)).
law(mode(1),yes,raises(type_error(callable,1))).
law(mode(p(_)),yes,raises(instantiation_error)).
law(mode(p(0)),yes,raises(type_error(mode,0))).
law(mode(p(bad)),yes,raises(domain_error(mode,bad))).
law(mode(p(+integer)),yes,raises(type_error(mode,+integer))).
law(mode([p(-)]),yes,raises(type_error(mode,p(-)))).
law(mode(1:p(-)),yes,raises(type_error(mode,1))).
law(mode(true),yes,raises(permission_error(modify,static_procedure,true/0))).
law(mode(atom(-)),yes,raises(permission_error(modify,static_procedure,atom/1))).
law((mode(point(?,+,-)),catch(mode(point(+,bad,-)),error(domain_error(mode,bad),_),true),
     predicate_property(point(_,_,_),mode(M))),M,[point(?,+,-)]).
law((mode(added(-)), \+ current_predicate(added/1), assertz(added(here)),
     predicate_property(added(_),mode(added(-))),abolish(added/1),
     assertz(added(again)), \+ predicate_property(added(_),mode(_))),ok,[ok]).

:- initialization((check_laws(modes),halt),main).
