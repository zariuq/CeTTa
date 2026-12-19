:- module(error, [type_error/2, domain_error/2, permission_error/3, existence_error/2,
                  representation_error/1, resource_error/1, syntax_error/1,
                  uninstantiation_error/1, is_of_type/2]).

type_error(Type, X) :- throw(error(type_error(Type, X), _)).
domain_error(Type, X) :- throw(error(domain_error(Type, X), _)).
permission_error(Op, Type, X) :- throw(error(permission_error(Op, Type, X), _)).
existence_error(Type, X) :- throw(error(existence_error(Type, X), _)).
representation_error(Reason) :- throw(error(representation_error(Reason), _)).
resource_error(Reason) :- throw(error(resource_error(Reason), _)).
syntax_error(Reason) :- throw(error(syntax_error(Reason), _)).
uninstantiation_error(X) :- throw(error(uninstantiation_error(X), _)).
is_of_type(Type, X) :- catch(must_be(Type, X), error(_, _), fail).
