/* Where a program reads, set aside while it reads something else. The place of
 * the last term, as '$reading' has it, and the current input come back. */
:- module(system_input_contexts, ['$push_input_context'/1, '$pop_input_context'/0, '$input_context'/1]).

'$push_input_context'(Type) :-
    (   atom(Type) -> true
    ;   var(Type) -> wrong(instantiation_error)
    ;   wrong(type_error(atom, Type))
    ),
    current_input(Stream),
    (   source_location(File, Line) -> true ; File = (-), Line = 0   ),
    (   nb_current('$reading', Place) -> true ; Place = []   ),
    contexts(Contexts),
    nb_setval('$input_contexts', [context(input(Type,File,Line,Stream), Place)|Contexts]).

wrong(Formal) :- throw(error(Formal, context(system:'$push_input_context'/1, _))).

contexts(Contexts) :- ( nb_current('$input_contexts', Contexts0) -> Contexts = Contexts0 ; Contexts = [] ).

'$pop_input_context' :-
    contexts([context(input(_,_,_,Stream), Place)|Contexts]),
    nb_setval('$input_contexts', Contexts),
    nb_setval('$reading', Place),
    catch(set_input(Stream), _, set_input(user_input)).

'$input_context'(Inputs) :- contexts(Contexts), inputs(Contexts, Inputs0), Inputs = Inputs0.

inputs([], []).
inputs([context(Input, _)|Contexts], [Input|Inputs]) :- inputs(Contexts, Inputs).
