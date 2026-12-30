/* Resources: files that a program names with clauses of resource/2,3 and opens by
 * that name, wherever they are. */
:- module(system_resources, [open_resource/2, open_resource/3, current_resource/2]).
:- autoload(library(error), [existence_error/2, instantiation_error/1, type_error/2]).

:- meta_predicate open_resource(:, -), open_resource(:, -, +), current_resource(:, ?).

open_resource(Name, Stream) :- open_resource(Name, Stream, []).

/* The third argument is a list of options for open/4. Anything else is the stream: the
 * second argument was once the class of the resource. */
open_resource(Name, Stream, Options) :-
    (   is_list(Options) -> opened(Name, Stream, Options)
    ;   is_dict(Options) -> '$options'(Options, List), opened(Name, Stream, List)
    ;   opened(Name, Options, [])
    ).

opened(Module:Name, Stream, Options) :-
    (   ( current_resource(Module:Name, File) ; current_resource(user:Name, File) )
    ->  absolute_file_name(File, Path), open(Path, read, Stream, Options)
    ;   ( var(Module) ; var(Name) ) -> instantiation_error(Name)
    ;   ( atom(Name) ; string(Name) ) -> existence_error(resource, Module:Name)
    ;   type_error(string, Name)
    ).

/* current_resource(:Name, ?File): a clause resource(Name, File, Options) says the same as
 * resource(Name, File), and so does the older resource(Name, Class, File). */
current_resource(Module:Name, File) :-
    current_module(Module),
    (   declared(Module:resource(_, _)), Module:resource(Name, File)
    ;   declared(Module:resource(_, _, _)), Module:resource(Name, Second, Third),
        (   is_list(Third) -> File = Second ; File = Third   )
    ).

declared(Goal) :- predicate_property(Goal, defined), !.
