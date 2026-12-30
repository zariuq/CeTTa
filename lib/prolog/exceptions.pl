/* Kinds of exceptions with names, and a catch/4 for the exceptions of one kind. */
:- module(exceptions, [catch/4, exception/2, exception_type/2]).
:- autoload(library(error), [existence_error/2]).
:- meta_predicate catch(0, :, ?, 0), exception(:, ?), exception_type(:, +).

/* error_term(?Type, ?Formal) has the kinds of error(Formal, _), exception_term(?Type, ?Ball) those of
 * other balls. Libraries can add to both. */
:- multifile error_term/2, exception_term/2.
:- dynamic error_term/2, exception_term/2.
error_term(file_error, existence_error(source_sink, _)).
error_term(file_error, permission_error(open, source_sink, _)).
error_term(file_error, resource_error(max_files)).
error_term(file_error, representation_error(max_symbolic_links)).
error_term(file_error, representation_error(max_path_length)).
error_term(network_error, socket_error(_, _)).
error_term(network_error, timeout_error(_, _)).
error_term(network_error, io_error(_, _)).
error_term(timeout, timeout_error(_, _)).
error_term(evaluation_error, evaluation_error(_)).
exception_term(timeout, time_limit_exceeded).
exception_term(timeout, time_limit_exceeded(_)).

/* local_type(?Module, ?Form, ?Type, ?Ball): declared in Module. The form is error or other. */
:- multifile local_type/4.
:- dynamic local_type/4.

/* catch(:Goal, :Type, ?Ball, :Recovery): what is not of this Type or does not unify goes on. A Ball
 * that is known and not of this Type makes the call fail before Goal runs. */
catch(Goal, Type, Ball, Recovery) :-
    ( var(Ball) -> true ; is_exception(Type, Ball) ),
    catch(Goal, Caught,
          ( Ball = Caught, is_exception(Type, Ball) -> true ; throw(Caught) )),
    ( var(Caught) -> true ; !, call(Recovery) ).

/* exception(:Type, ?Ball): a Ball that is not known yet is looked at when it gets a value. */
exception(Type, Ball) :- var(Ball), !, freeze(Ball, exceptions:is_exception(Type, Ball)).
exception(Type, Ball) :- is_exception(Type, Ball).

is_exception(Module:Type, Ball) :-
    (   kind(Type, Module, Pattern), subsumes_term(Pattern, Ball) -> true
    ;   ( var(Type) ; kind(Type, Module, _) ) -> fail
    ;   existence_error(exception_type, Type)
    ).

/* Without a name the kinds of the module are meant, not the common ones. */
kind(Type, Module, Pattern) :- seen(Module, error, Type, Pattern).
kind(Type, _, error(Formal, _)) :- nonvar(Type), error_term(Type, Formal).
kind(Type, Module, Pattern) :- seen(Module, other, Type, Pattern).
kind(Type, _, Pattern) :- nonvar(Type), exception_term(Type, Pattern).

/* A module that declares none of a form has those of the module it inherits from. */
seen(Module, Form, Type, Pattern) :-
    (   local_type(Module, Form, _, _) -> local_type(Module, Form, Type, Pattern)
    ;   current_module(Module), import_module(Module, Above), seen(Above, Form, Type, Pattern)
    ).

/* :- exception_type(+Type, +Ball): a kind for this module. */
exception_type(_:Type, Ball) :- throw(error(context_error(nodirective, exception_type(Type, Ball)), _)).

declared(Type0, Ball, Clauses) :-
    prolog_load_context(module, Module0), strip_module(Module0:Type0, Module, Type),
    ( var(Type) -> throw(error(instantiation_error, _)) ; true ),
    ( nonvar(Ball), Ball = error(_, _) -> Form = error ; Form = other ),
    Clauses = [(:- multifile(exceptions:local_type/4)),
               exceptions:local_type(Module, Form, Type, Ball)].

:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion((:- exception_type(Type, Ball)), Clauses) :-
    exceptions:declared(Type, Ball, Clauses).
