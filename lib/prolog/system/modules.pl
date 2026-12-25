/* Modules that a program takes back. */
:- module(system_modules, [abolish_module/1]).

abolish_module(Module) :-
    (   var(Module) -> refuse(instantiation_error)
    ;   Module \== [], \+ atom(Module) -> refuse(type_error(atom, Module))
    ;   \+ current_module(Module) -> true
    ;   ( Module == user ; module_property(Module, class(system)) )
    ->  throw(error(permission_error(abolish, module, Module),
                    context(abolish_module/1, 'system module')))
    ;   (   module_property(Module, file(File)) -> unload_file(File) ; true   ),
        '$empty_module'(Module)
    ).

refuse(Error) :- throw(error(Error, context(system:'$abolish_module'/1, _))).
