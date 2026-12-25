% Files whose names have a scheme, Scheme://Rest.
:- use_module(laws).
:- discontiguous law/3.

:- dynamic asked/2.
hook(Operation, IRI, Answer) :- assertz(asked(Operation, IRI)), answer(Operation, IRI, Answer).
answer(open(read, _), "mem://text", S) :- open_string("hello\n", S).
answer(open(read, _), "mem://odd", odd).
answer(open(read, _), "mem://unbound", _).
answer(open(read, _), "mem://ball", _) :- throw(oops).
answer(open(write, _), "mem://null", S) :- open_null_stream(S).
answer(access(_), "mem://text", true).
answer(access(_), "mem://none", false).
answer(access(_), "mem://on", on).
answer(access(_), "mem://odd", odd).
answer(access(_), "mem://twice", false).
answer(access(_), "mem://twice", true).
answer(access(_), "mem://unbound", _).
answer(access(_), "mem://ball", _) :- throw(oops).
answer(time, "mem://text", 12).
answer(time, "mem://odd", odd).
answer(size, "mem://text", 7).
answer(size, "mem://odd", 1.5).
second(_, _, false).
:- register_iri_scheme(mem, hook, []).
:- register_iri_scheme(mem, second, []).

asks(Goal, Asked) :- retractall(asked(_, _)), ignore(Goal), findall(O-I, retract(asked(O, I)), Asked).

law((open('mem://text', read, S), read_string(S, _, T), close(S)), T, ["hello\n"]).
law((open("mem://text", read, S, [alias(iri_text)]), stream_property(X, alias(iri_text)), stream_property(X, file_name(F)),
     read_string(iri_text, _, T), close(iri_text)), S-F-T, [iri_text-'mem://text'-"hello\n"]).
law((see('mem://text'), read_string(current_input, _, T), seen), T, ["hello\n"]).
law((open('mem://null', write, S), close(S)), x, [x]).
law(asks((open('mem://text', read, S, [encoding(utf8), alias(a)]), close(S)), L), L, [[open(read, [encoding(utf8), alias(a)])-"mem://text"]]).
law(open('mem://other', read, _), x, raises(existence_error(source_sink, 'mem://other'))).
law(open('mem://odd', read, _), x, raises(existence_error(stream, odd))).
law(open('mem://unbound', read, _), x, raises(instantiation_error)).
law(open('mem://ball', read, _), x, throws(oops)).
law(open('mem://text', foo, _), x, raises(domain_error(io_mode, foo))).
law(open('mem://text', read, foo), x, raises(uninstantiation_error(foo))).

law((member(N, [text, none, on, twice, other]), atom_concat('mem://', N, F), exists_file(F)), N, [text, on]).
law((member(N, [text, none, on, twice, other]), atom_concat('mem://', N, F), access_file(F, read)), N, [text, on]).
law(exists_file("mem://text"), x, [x]).
law(exists_directory('mem://text'), x, [x]).
law(exists_file('mem://odd'), x, raises(type_error(bool, odd))).
law(exists_file('mem://unbound'), x, raises(instantiation_error)).
law(exists_file('mem://ball'), x, throws(oops)).
law((asks(exists_file('mem://text'), A), asks(exists_directory('mem://text'), B), asks(access_file('mem://text', append), C)), A+B+C,
    [[access(file)-"mem://text"]+[access(directory)-"mem://text"]+[access(write)-"mem://text"]]).
law(asks(access_file('mem://text', none), L), L, [[]]).
law(access_file('mem://text', foo), x, raises(domain_error(io_mode, foo))).
law(time_file('mem://text', T), T, [12.0]).
law(time_file('mem://other', _), x, []).
law(time_file('mem://odd', _), x, raises(type_error(float, odd))).
law(size_file('mem://text', S), S, [7]).
law(size_file('mem://other', _), x, []).
law(size_file('mem://odd', _), x, raises(type_error(integer, 1.5))).
law(is_absolute_file_name('mem://text'), x, [x]).
law(absolute_file_name('mem://text', F, [access(read), file_type(txt), file_errors(fail)]), F, []).
law(absolute_file_name('mem://text', F), F, ['mem://text']).

% A scheme that nobody registered, and names that have none.
law(exists_file('zzz://x'), x, raises(existence_error(iri_scheme, zzz))).
law(open('zzz://x', read, _), x, raises(existence_error(iri_scheme, zzz))).
law((member(F, ['m://x', 'Mem://x', 'mem:/x', '/mem://x', 'm1m://x', ' mem://x']), exists_file(F)), F, []).

law(register_iri_scheme(xx, hook, []), x, raises(context_error(nodirective, register_iri_scheme(xx, user:hook)))).

:- initialization(( check_laws(iris), halt )).
