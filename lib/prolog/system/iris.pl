/* Files that are named by an IRI, Scheme://Rest with a scheme of two or more
 * lower-case letters. What can be done with them is up to the hook that a
 * program registers for the scheme. */
:- module(system_iris, [register_iri_scheme/3, '$iri'/1]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- meta_predicate register_iri_scheme(+, :, +).

:- dynamic hook/2.
:- multifile hook/2.

/* The directive leaves a clause, which goes when its text is loaded again. */
register_iri_scheme(Scheme, Hook, _) :-
    (   '$own_directive'(register_iri_scheme(_, _, _))
    ->  compile_aux_clauses([system_iris:hook(Scheme, Hook)])
    ;   throw(error(context_error(nodirective, register_iri_scheme(Scheme, Hook)), _))
    ).

/* '$iri'(+Goal): what a built-in does whose file has such a name. */
'$iri'(open(Name, Mode, Stream)) :- opened(Name, Mode, Stream, [], open/3).
'$iri'(open(Name, Mode, Stream, Options)) :- opened(Name, Mode, Stream, Options, open/4).
'$iri'(see(Name)) :- opened(Name, read, Stream, [], see/1), see(Stream).
'$iri'(tell(Name)) :- opened(Name, write, Stream, [], tell/1), tell(Stream).
'$iri'(append(Name)) :- opened(Name, append, Stream, [], append/1), append(Stream).
'$iri'(exists_file(Name)) :- accessible(Name, file, exists_file/1).
'$iri'(exists_directory(Name)) :- accessible(Name, directory, exists_directory/1).
'$iri'(access_file(Name, Mode)) :-
    mode(Mode, [read, write, append, execute, search, exist, none], access_file/2),
    (   Mode == none -> true
    ;   Mode == append -> accessible(Name, write, access_file/2)
    ;   Mode == search -> accessible(Name, execute, access_file/2)
    ;   accessible(Name, Mode, access_file/2)
    ).
'$iri'(time_file(Name, Time)) :-
    asked(Name, time, Answer),
    (   var(Answer) -> wrong(instantiation_error, time_file/2)
    ;   number(Answer) -> Time is float(Answer)
    ;   wrong(type_error(float, Answer), time_file/2)
    ).
'$iri'(size_file(Name, Size)) :-
    asked(Name, size, Answer),
    (   var(Answer) -> wrong(instantiation_error, size_file/2)
    ;   integer(Answer) -> Size = Answer
    ;   wrong(type_error(integer, Answer), size_file/2)
    ).

asked(Name, Operation, Answer) :-
    '$text'(Name, 2, string, IRI),
    sub_atom(IRI, Before, _, _, '://'), sub_atom(IRI, 0, Before, _, Scheme), !,
    (   hook(Scheme, Hook) -> once(call(Hook, Operation, IRI, Answer))
    ;   throw(error(existence_error(iri_scheme, Scheme), _))
    ).

accessible(Name, Access, Predicate) :-
    asked(Name, access(Access), Answer),
    (   var(Answer) -> wrong(instantiation_error, Predicate)
    ;   memberchk(Answer, [true, on, 1]) -> true
    ;   \+ memberchk(Answer, [false, off, 0]), wrong(type_error(bool, Answer), Predicate)
    ).

mode(Mode, Modes, Predicate) :-
    (   var(Mode) -> wrong(instantiation_error, Predicate)
    ;   \+ atom(Mode) -> wrong(type_error(atom, Mode), Predicate)
    ;   memberchk(Mode, Modes) -> true
    ;   wrong(domain_error(io_mode, Mode), Predicate)
    ).

opened(Name, Mode, Stream, Options, Predicate) :-
    mode(Mode, [read, write, append, update], Predicate),
    '$option_values'(Options, [alias-atom], [Alias], Predicate),
    (   asked(Name, open(Mode, Options), Answer) -> true
    ;   throw(error(existence_error(source_sink, Name), context(system:Predicate, 'No such file or directory')))
    ),
    (   var(Answer) -> wrong(instantiation_error, Predicate)
    ;   is_stream(Answer) -> true
    ;   wrong(existence_error(stream, Answer), Predicate)
    ),
    '$text'(Name, 2, string, IRI), atom_string(File, IRI), set_stream(Answer, file_name(File)),
    (   nonvar(Alias) -> set_stream(Answer, alias(Alias)), Stream = Alias
    ;   var(Stream) -> Stream = Answer
    ;   wrong(uninstantiation_error(Stream), Predicate)
    ).

wrong(Formal, Predicate) :- throw(error(Formal, context(system:Predicate, _))).
