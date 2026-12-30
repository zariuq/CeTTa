/* listing/0,1,2 and portray_clause/1,2,3: clauses laid out as in a program. */
:- module(prolog_listing, [listing/0, listing/1, listing/2,
                           portray_clause/1, portray_clause/2, portray_clause/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).
:- autoload(library(prolog_clause), ['$stored_form'/4]).

:- module_transparent listing/0.
:- meta_predicate listing(:), listing(:, +), portray_clause(+, +, :).

/* listing(:Request, +Options): the predicates asked for, each with its
 * declarations. Request is Name, Name/Arity, Name//Arity, a head, for the
 * clauses that unify with it, a variable, for a whole module, the reference
 * of a clause, or a list of these, and may have a module before it. Without
 * one, or with user, every module is searched. Options are source(true), for
 * the text as it stands in the file, variable_names(generated), for names that
 * are not looked up there, and those of portray_clause/3. */
listing :- context_module(Module), listing(Module:_, []).
listing(Request) :- listing(Request, []).
listing(Request, Options) :-
    layout(Options, Layout),
    option(source(Source), Options, false),
    option(variable_names(Names), Options, source),
    ( Source = true -> Want = text ; Names = source -> Want = names ; Want = nothing ),
    inner(Request, Module, Spec),
    requested(Spec, Module, Module, Entries, End),
    clauses(Entries, Want, 0, Places0),
    msort(Places0, Places),
    from_files(Places, Want),
    current_output(Out),
    forall(member(Entry, Entries), entry(Entry, Out, Layout)),
    end(End).

/* What was found before an error is shown first. */
end(true).
end(throw(Error)) :- throw(Error).

/* Of several modules before a term the last one counts. */
inner(Module0:Spec0, Module, Spec) :-
    (   nonvar(Spec0), Spec0 = Module1:_, ( var(Module1) ; atom(Module1) )
    ->  inner(Spec0, Module, Spec)
    ;   Module = Module0, Spec = Spec0
    ).

/* requested(+Spec, +Module, +Context, -Entries, -End): a predicate of another
 * module than Context is shown with its module. End is a goal. */
requested(Spec, Module, Context, Entries, End) :-
    (   is_list(Spec) -> each(Spec, Module, Entries, End)
    ;   catch(( entries(Spec, Module, Context, Entries) -> End = true ; Entries = [], End = fail ),
              Error, ( Entries = [], End = throw(Error) ))
    ).

each([], _, [], true).
each([Element|Elements], Context, Entries, End) :-
    inner(Context:Element, Module, Spec),
    requested(Spec, Module, Context, Entries0, End0),
    (   End0 == true
    ->  append(Entries0, Entries1, Entries), each(Elements, Context, Entries1, End)
    ;   Entries = Entries0, End = End0
    ).

/* An entry is entry(Kind, Module:Head, Context, Clauses), where Kind is before
 * or after, for the place of an empty line, or clause(Ref). */
entries(Spec, Module, Context, Entries) :-
    (   var(Spec), Module == Context, atom(Module)
    ->  findall(Name/Arity, own(Module, Name, Arity), Found0),
        sort(Found0, Found),
        findall(entry(before, Module:Head, Context, _),
                ( member(Name/Arity, Found), functor(Head, Name, Arity) ), Entries)
    ;   blob(Spec, clause)
    ->  \+ clause_property(Spec, erased),
        clause_property(Spec, predicate(Home:Name/Arity)), !,
        functor(Head, Name, Arity),
        Entries = [entry(clause(Spec), Home:Head, Context, _)]
    ;   pattern(Spec, Module, Name, Arity, Head),
        ( Module == user -> true ; Within = Module ),
        findall(Home:Name/Arity, visible(Within, Name, Arity, Home), Found0),
        sort(Found0, Found),
        ( Found == [] -> missing(Module, Spec) ; true ),
        findall(entry(after, Home:Head, Context, _),
                ( member(Home:Name/Arity, Found), functor(Head, Name, Arity) ), Entries)
    ).

/* pattern(+Spec, +Module, -Name, -Arity, -Head): what Spec leaves open stays
 * unbound. */
pattern(Spec, _, _, _, _) :- var(Spec), !.
pattern(Name/Arity, Module, Name, Arity, _) :- !,
    ( integer(Arity), Arity < 0 -> domain_error(not_less_than_zero, Arity) ; true ),
    (   ( var(Name) ; atom(Name) ), ( var(Arity) ; integer(Arity) ) -> true
    ;   missing(Module, Name/Arity)
    ).
pattern(Name//Arguments, Module, Name, Arity, _) :- !,
    ( var(Arguments) -> true ; Arity is Arguments+2 ),
    ( ( var(Name) ; atom(Name) ) -> true ; missing(Module, Name//Arguments) ).
pattern(Name, _, Name, _, _) :- atom(Name), !.
pattern(Head, Module, Name, Arity, Head) :- compound(Head), \+ blob(Head, _), !,
    compound_name_arity(Head, Name, Arity),
    ( atom(Name), Head \= _:_ -> true ; missing(Module, Head) ).
pattern(Spec, _, _, _, _) :- type_error(predicate_indicator, Spec).

missing(Module, Spec) :-
    ( Module == user -> Asked = Spec ; Asked = Module:Spec ),
    existence_error(procedure, Asked).

/* The predicates of a module, and those that it imports from their homes. */
visible(Module, Name, Arity, Home) :-
    current_module(Module),
    current_predicate(Module:Name/Defined), Defined = Arity,
    functor(Head, Name, Arity),
    ( predicate_property(Module:Head, imported_from(From)) -> Home = From ; Home = Module ).

/* The predicates that the listing of a whole module shows. */
own(Module, Name, Arity) :-
    visible(Module, Name, Arity, Home), Home == Module,
    \+ sub_atom(Name, 0, _, _, '$'),
    functor(Head, Name, Arity),
    (   member(Property, [dynamic, multifile, foreign, number_of_clauses(_)]),
        predicate_property(Module:Head, Property)
    ->  true
    ).

/* clauses(+Entries, +Want, +N, -Places): the clauses of all entries, numbered
 * from N, as clause(N, Ref, Place, Found). Those that are to be looked up in a
 * file are also in Places, as place(File, Line, N, Predicate, Ref, Found). */
clauses([], _, _, []).
clauses([entry(Kind, Predicate, _, Clauses)|Entries], Want, N0, Places) :-
    (   Kind \= clause(_), predicate_property(Predicate, foreign) -> Refs = []
    ;   ( Kind = clause(Ref) -> true ; true ),
        ( ( Want == text ; predicate_property(Predicate, ssu) ) -> Which = all ; Which = Want ),
        findall(Ref-Place, ( clause(Predicate, Body, Ref), place(Which, Predicate-Body, Ref, Place) ), Refs)
    ),
    numbered(Refs, Predicate, N0, N, Clauses, Places, Places1),
    clauses(Entries, Want, N, Places1).

place(Which, Clause, Ref, Place) :-
    (   ( Which == all -> true ; Which == names, \+ ground(Clause) ),
        clause_property(Ref, file(File)), clause_property(Ref, line_count(Line))
    ->  Place = File:Line
    ;   Place = none
    ).

numbered([], _, N, N, [], Places, Places).
numbered([Ref-Place|Refs], Predicate, N0, N, [clause(N0, Ref, Place, Found)|Clauses], Places, Places2) :-
    (   Place = File:Line -> Places = [place(File, Line, N0, Predicate, Ref, Found)|Places1]
    ;   Places = Places1
    ),
    N1 is N0+1,
    numbered(Refs, Predicate, N1, N, Clauses, Places1, Places2).

/* from_files(+Places, +Want): each file is read once, from its first line that
 * is asked for to the last. Found is bound to names(Names, Rule), with the names
 * of the clause's variables in their order, where Rule is guarded for
 * Head, Guard => Body, or to text(Text, Before), where Before is bound to the
 * number of the clause that Text follows directly, if there is one. It stays
 * unbound if the file does not have the clause there any more. */
from_files([], _).
from_files([Place|Places], Want) :-
    arg(1, Place, File), of_file(Places, File, Here, Others),
    (   file_text(File, Text)
    ->  setup_call_cleanup(open_string(Text, In),
            setup_call_cleanup(open_string(Text, Copy),
                               from_lines([Place|Here], Want, In, Copy, 0, [], [], none),
                               close(Copy)),
            close(In))
    ;   true
    ),
    from_files(Others, Want).

of_file([Place|Places], File, [Place|Here], Others) :-
    arg(1, Place, File1), File1 == File, !,
    of_file(Places, File, Here, Others).
of_file(Others, _, [], Others).

file_text(File, Text) :-
    catch(open(File, read, In), error(_, _), fail),
    call_cleanup(read_string(In, _, Text), close(In)).

/* from_lines(+Places, +Want, +In, +Copy, +Line, +Terms, +Next, +Last): Terms are
 * those that begin on Line, the last one that was read, and Next those after the
 * one found last. The terms of a line come in the order of its clauses, if
 * nothing was added between them, and several clauses may come from one term. */
from_lines([], _, _, _, _, _, _, _).
from_lines([place(_, Line, N, Predicate, Ref, Found)|Places], Want, In, Copy, Line0, Terms0, Next0, Last0) :-
    ( clause_property(Ref, module(Module)) -> true ; Module = user ),
    (   Line == Line0 -> Terms = Terms0, Next = Next0, Last = Last0
    ;   findall(Read, ( to_line(Line, In), on_line(Line, In, Module, Read) ), Reads),
        with_texts(Reads, Want, Copy, Last0, Last, Terms), Next = Terms
    ),
    (   ( read_as(Next, Module, Predicate, Ref, Names, Rest) ; read_as(Terms, Module, Predicate, Ref, Names, Rest) )
    ->  Rest = [term(Term, _, Text, Before, Number)|Next1],
        ( Number = N -> true ; true ),
        found(Want, Names, Term, Text, Before, Found)
    ;   Next1 = Next
    ),
    from_lines(Places, Want, In, Copy, Line, Terms, Next1, Last).

found(text, _, _, Text, Before, text(Text, Before)) :- !.
found(Want, Names, Term, _, _, names(Names1, Rule)) :-
    ( Want == names -> Names1 = Names ; Names1 = [] ),
    ( bare(Term, ((_, _) => _)) -> Rule = guarded ; Rule = plain ).

to_line(Line, In) :-
    line_count(In, Now),
    (   Now >= Line -> Now =:= Line
    ;   read_string(In, "\n", "", End, _), End \== -1, to_line(Line, In)
    ).

/* The terms that begin on a line, one after the other. */
on_line(Line, In, Module, Read) :-
    catch(read_term(In, Term, [ module(Module), variable_names(Names), subterm_positions(Place),
                                syntax_errors(error) ]),
          error(syntax_error(_), _), fail),
    Term \== end_of_file,
    arg(1, Place, Start), character_count(In, End),
    (   Read = read(Term, Names, Start, End)
    ;   more(Line, In), on_line(Line, In, Module, Read)
    ).

more(Line, In) :-
    line_count(In, Line), peek_char(In, Char),
    Char \== end_of_file, Char \== '%',
    ( char_type(Char, space) -> get_char(In, _), more(Line, In) ; true ).

/* with_texts(+Reads, +Want, +Copy, +Last0, -Last, -Terms): each term that was
 * read with its text, the number of the clause before it, or none if there is
 * more than blanks and comments between them, and its own, which is bound when
 * its clause is found. */
with_texts([], _, _, Last, Last, []).
with_texts([read(Term, Names, Start, End)|Reads], Want, Copy, Last0, Last, [term(Term, Names, Text, Before, N)|Terms]) :-
    (   Want == text
    ->  text_to(Start, Copy, Between), text_to(End, Copy, Text),
        ( only_layout(Between) -> Before = Last0 ; Before = none )
    ;   true
    ),
    with_texts(Reads, Want, Copy, N, Last, Terms).

text_to(End, In, Text) :- character_count(In, Start), Length is End-Start, read_string(In, Length, Text).

only_layout(Text) :-
    split_string(Text, "", " \t\r\n", [Rest]),
    (   Rest == "" -> true
    ;   setup_call_cleanup(open_string(Rest, In), catch(read(In, Term), error(_, _), fail), close(In)),
        Term == end_of_file
    ).

/* read_as(+Terms, +Module, +Predicate, +Ref, -Names, -Rest): Rest begins with
 * the first of the terms that is the clause Ref. */
read_as(Terms, Module, Home:Head, Ref, Names, Rest) :-
    append(_, Rest, Terms), Rest = [term(Term, Names0, _, _, _)|_],
    findall(Variables,
            ( functor(Head, Name, Arity), functor(Plain, Name, Arity), clause(Home:Plain, Body, Ref),
              term_variables(Plain-Body, Variables),
              same_clause(Term, Module, Plain, Body), bind_to_names(Names0) ),
            [Names]), !.

bind_to_names([]).
bind_to_names([Name=V|Names]) :- ( var(V) -> V = Name ; true ), bind_to_names(Names).

/* same_clause(+Read, +Module, +Head, +Body): what was read is this clause, as
 * it stands, or as a grammar rule, or with its goals expanded in Module, or with
 * the first unifications of its body in the head. */
same_clause(Read0, Module, Head, Body) :-
    bare(Read0, Read),
    ( Read = (_ --> _) -> catch(dcg_translate_rule(Read, Text), _, fail) ; Text = Read ),
    ( Clause = Text ; '$stored_form'(Text, _, Clause, _) ),
    parts(Clause, Head0, Body0), bare(Head0, Head1),
    (   Head1-Body0 =@= Head-Body -> Head1-Body0 = Head-Body
    ;   functor(Head, Name, Arity), functor(Head1, Name, Arity),
        goals(Body, Goals, []),
        ( Body1 = Body0 ; expanded(Body0, Module, Body1) ),
        goals(Body1, Goals1, []),
        Head1-Goals1 =@= Head-Goals
    ->  Head1-Goals1 = Head-Goals
    ).

bare(Term, Bare) :- ( nonvar(Term), Term = _:Inner -> bare(Inner, Bare) ; nonvar(Term), Bare = Term ).

parts((Head :- Body), Head1, Body1) :- !, Head1 = Head, Body1 = Body.
parts((Head, Guard => Body), Head1, Body1) :- !, Head1 = Head, Body1 = (Guard, !, Body).
parts((Head => Body), Head1, Body1) :- !, Head1 = Head, Body1 = Body.
parts(Head, Head, true).

expanded(Body0, Module, Body) :-
    setup_call_cleanup('$set_source_module'(Old, Module),
                       catch(expand_goal(Body0, Body), _, fail),
                       '$set_source_module'(Old)),
    Body \== Body0.

/* goals(+Body, -Goals, ?Rest): the goals of a body without what may change
 * when it is stored: how conjunctions lean, the modules before goals, the call
 * around a variable and the bar for a semicolon. */
goals(Body, Goals, Rest) :- var(Body), !, Goals = [Body|Rest].
goals(_:Body, Goals, Rest) :- !, goals(Body, Goals, Rest).
goals(call(Body), Goals, Rest) :- \+ bare(Body, _), !, goals(Body, Goals, Rest).
goals((A, B), Goals, Rest) :- !, goals(A, Goals, Goals1), goals(B, Goals1, Rest).
goals((A ; B), [(As ; Bs)|Rest], Rest) :- !, goals(A, As, []), goals(B, Bs, []).
goals('|'(A, B), Goals, Rest) :- !, goals((A ; B), Goals, Rest).
goals((A -> B), [(As -> Bs)|Rest], Rest) :- !, goals(A, As, []), goals(B, Bs, []).
goals((A *-> B), [(As *-> Bs)|Rest], Rest) :- !, goals(A, As, []), goals(B, Bs, []).
goals(\+ A, [\+ As|Rest], Rest) :- !, goals(A, As, []).
goals($(A), [$(As)|Rest], Rest) :- !, goals(A, As, []).
goals(Goal, [Goal|Rest], Rest).

/* entry(+Entry, +Out, +Layout): the declarations of a predicate, its clauses
 * and an empty line. */
entry(entry(Kind, Home:Head, Context, Clauses), Out, Layout) :-
    functor(Head, Name, Arity), functor(Plain, Name, Arity), Predicate = Home:Plain,
    ( Kind == before -> nl(Out) ; true ),
    ( Kind = clause(_) -> true ; about(Predicate, Name/Arity, Context, Clauses, Out) ),
    ( predicate_property(Predicate, ssu) -> Neck = (=>) ; Neck = (:-) ),
    forall(member(Clause, Clauses), show(Clause, Predicate, Context, Neck, Out, Layout)),
    ( Kind == after -> nl(Out) ; true ).

about(Home:Plain, Indicator, Context, Clauses, Out) :-
    with_module(Home, Context, Indicator, Shown),
    (   predicate_property(Home:Plain, foreign)
    ->  format(Out, '%   Foreign: ~q~n%   Implemented in C~n', [Shown])
    ;   (   Home == user, predicate_property(system:Plain, built_in)
        ->  format(Out, '%   NOTE: system definition has been overruled for ~q~n', [Shown])
        ;   true
        ),
        findall(Declaration, declaration(Home:Plain, Shown, Context, Declaration), Declarations),
        forall(member(Declaration, Declarations), format(Out, ':- ~q.~n', [Declaration])),
        ( Declarations == [] -> true ; nl(Out) ),
        (   Clauses == [], predicate_property(Home:Plain, thread_local)
        ->  format(Out, '%   No thread has clauses for ~q~n', [Shown])
        ;   true
        )
    ).

with_module(Home, Context, Term, Shown) :-
    ( ( var(Context) ; Home == Context ) -> Shown = Term ; Shown = Home:Term ).

declaration(Predicate, Shown, _, table(Shown as How)) :-
    findall(How, predicate_property(Predicate, tabled(How)), Hows0),
    reverse(Hows0, Hows), joined(Hows, How).
declaration(Predicate, Shown, _, Declaration) :-
    member(Property, [thread_local, dynamic, volatile, multifile, public]),
    predicate_property(Predicate, Property),
    Declaration =.. [Property, Shown].
declaration(Home:Plain, Shown, Context, Declaration) :-
    (   predicate_property(Home:Plain, meta_predicate(Specs))
    ->  ( Home == system -> Shown1 = Specs ; with_module(Home, Context, Specs, Shown1) ),
        Declaration = meta_predicate(Shown1)
    ;   predicate_property(Home:Plain, transparent), Declaration = module_transparent(Shown)
    ).

joined([Term], Joined) :- !, Joined = Term.
joined([Term|Terms], (Term, Joined)) :- joined(Terms, Joined).

/* A clause that was erased in the meantime is left out. */
show(clause(N, Ref, Place, Found), Home:Head, Context, Neck, Out, Layout) :-
    (   nonvar(Found), Found = text(Text, Before)
    ->  Place = File:Line,
        ( integer(Before), N =:= Before+1 -> true ; format(Out, '% From ~w:~w~n', [File, Line]) ),
        write(Out, Text), nl(Out)
    ;   clause(Home:Head, Body, Ref)
    ->  ( nonvar(Found) -> Found = names(Names, Rule) ; Place == none -> Rule = plain ; true ),
        (   nonvar(Names), Names \== []
        ->  term_variables(Head-Body, Variables), named(Variables, Names, Used)
        ;   Used = []
        ),
        ( ( var(Context) ; Home == Context ) -> true ; format(Out, '~q:', [Home]) ),
        (   Neck == (=>), Rule \== plain, guarded(Body, Guard, Goals) -> Clause = (Head, Guard => Goals)
        ;   Clause =.. [Neck, Head, Body]
        ),
        laid_out(Clause, Used, Out, Layout)
    ;   true
    ).

/* A guard is stored as the goals before a cut. A rule that was added has none,
 * and one from a file is told by its text there. */
guarded((Guard, !, Goals), Guard, Goals) :- !.
guarded((Goal, Body), (Goal, Guard), Goals) :- guarded(Body, Guard, Goals).

named([], [], []).
named([Variable|Variables], [Name|Names], Used) :-
    ( var(Name) -> Used = Used1 ; Variable = '$VAR'(Name), Used = [Name|Used1] ),
    named(Variables, Names, Used1).

/* portray_clause(+Stream, +Clause, :Options): the clause with a full stop and
 * a newline. Options are indent(Columns), variable_names(Names), module(M) for
 * operators and declarations of goal arguments, and those of write_term/2. */
portray_clause(Clause) :- current_output(Out), portray_clause(Out, Clause, []).
portray_clause(Out, Clause) :- must_be(stream, Out), portray_clause(Out, Clause, []).
portray_clause(Out, Clause, _:Options) :-
    layout(Options, Layout),
    option(variable_names(Names), Options, []),
    copy_term_nat(Clause-Names, Copy-Names1),
    bind_names(Names1, Used),
    ( Used == [] -> true ; with_output_to(string(_), write_term(Names1, [variable_names(Names1)])) ),
    laid_out(Copy, Used, Out, Layout).

bind_names(Names, []) :- var(Names), !, Names = [].
bind_names([], []).
bind_names([Name=Value|Names], [Name|Used]) :-
    ( var(Value) -> Value = '$VAR'(Name) ; true ),
    bind_names(Names, Used).

/* layout(+Options, -Layout): layout(Indent, Module, Write, Size, Measure), where
 * Write are the options for writing. Size are those by which a term is measured:
 * as write/1 has it, whatever the defaults here. Measure is count if the text of
 * a term is as long as the term has parts. */
layout(Options, layout(0, user, Write, Size, count)) :- Options == [], !, defaults(Write, Size).
layout(Options0, layout(Indent, Module, Write, Size, Measure)) :-
    '$options'(Options0, Options),
    ( member(Option, Options), var(Option) -> instantiation_error(Option) ; true ),
    option(indent(Indent), Options, 0),
    option(module(Module), Options, user), must_be(atom, Module),
    own_options(Options, Own),
    defaults(Write0, Size0),
    append(Write0, Own, Write),
    append(Own, Size0, Size),
    ( Own == [] -> true ; write_length(a, _, Write) ),
    ( option(max_depth(_), Own) -> Measure = text ; Measure = count ).

defaults([portray(false), numbervars(true), quoted(true), spacing(next_argument)], [priority(999), portray(false)]).

own_options([], []).
own_options([Option|Options], Own) :-
    (   ( Option = (Name=_) -> true ; functor(Option, Name, 1) ),
        memberchk(Name, [indent, variable_names, source, portray, portray_goal])
    ->  Own = Own1
    ;   Own = [Option|Own1]
    ),
    own_options(Options, Own1).

/* laid_out(+Clause, +Used, +Out, +Layout): the variables of Clause that have no
 * name yet get one that is not in Used. */
laid_out(Clause, Used, Out, layout(Indent, Module, Write, Size, Measure0)) :-
    name_variables(Clause, Used),
    ( cyclic_term(Clause) -> Open = open(0, 1, []) ; Open = finite ),
    ( Open == finite, term_size(Clause, Cells), Cells > 1000 -> Measure = Measure0 ; Measure = text ),
    S = style(Out, Module, Write, Size, Measure, Open),
    tab(Out, Indent), Column is Indent,
    statement(Clause, Column, S),
    write_term(Out, '.', [partial(true)]), nl(Out).

/* A variable that occurs once is written as _, and the others get the letters
 * A, B, ... Z, A1, B1, ... that are no name already. */
name_variables(Term, _) :- ground(Term), !.
name_variables(Term, Used) :-
    ( cyclic_term(Term) -> true ; term_singletons(Term, Single), anonymous(Single) ),
    (   Used == [] -> numbervars(Term, 0, _)
    ;   findall(N, ( member(Name, Used), letter_number(Name, N) ), Taken0), sort(Taken0, Taken),
        term_variables(Term, Variables), letters(Variables, 0, Taken)
    ).

anonymous([]).
anonymous(['$VAR'('_')|Variables]) :- anonymous(Variables).

letters([], _, _).
letters([Variable|Variables], N, Taken) :-
    N1 is N+1,
    (   Taken = [N|Taken1] -> letters([Variable|Variables], N1, Taken1)
    ;   Variable = '$VAR'(N), letters(Variables, N1, Taken)
    ).

letter_number(Name, N) :-
    atom_codes(Name, [Letter|Digits]), between(0'A, 0'Z, Letter),
    (   Digits == [] -> Round = 0
    ;   Digits = [First|_], First =\= 0'0, \+ ( member(Digit, Digits), \+ between(0'0, 0'9, Digit) ),
        number_codes(Round, Digits)
    ),
    N is Round*26+Letter-0'A.

/* style(Out, Module, Write, Size, Measure, Open): what each part of a clause is
 * written with. Open are the terms that are being taken apart, if the clause has
 * cycles. */

/* The cursor is where the clause begins, and Indent is the column of its
 * following lines. */
statement((Head :- Body), Indent, S) :- !,
    ( Body == true -> body(Head, Indent, 1200, S) ; rule(Head, ' :-', Body, Indent, S) ).
statement((Head --> Body), Indent, S) :- !, rule(Head, ' -->', Body, Indent, S).
statement((Head => Body), Indent, S) :- !, rule(Head, ' =>', Body, Indent, S).
statement((:- Directive), Indent, S) :- !,
    out(S, Out), write(Out, ':- '),
    (   Directive = module(Module, Exports), ( Exports = [_|_] ; Exports == [] )
    ->  write(Out, 'module('), line_position(Out, Column),
        write_term(Out, Module, [quoted(true), numbervars(true), priority(999)]), write(Out, ','),
        line(Out, Column),
        ( Exports == [] -> write(Out, []) ; opening(Exports, S, S1), list(Exports, S1) ),
        write(Out, ')')
    ;   Column is Indent+3, body(Directive, Column, 1199, S)
    ).
statement((?- Goal), Indent, S) :- !,
    out(S, Out), write(Out, '?- '),
    Column is Indent+3, body(Goal, Column, 1199, S).
statement(Clause, Indent, S) :- body(Clause, Indent, 1200, S).

rule(Head, Neck, Body, Indent, S) :-
    out(S, Out),
    term(Head, 1199, S), write(Out, Neck),
    Column is Indent+4, line(Out, Column),
    (   Body = Module:Goal, atom(Module), control(Goal)
    ->  opening(Body, S, S1),
        text(Module, 999, S), write(Out, ':'), line(Out, Column), write(Out, '(   '),
        Column1 is Column+4, body(Goal, Column1, 1200, S1),
        line(Out, Column), write(Out, ')')
    ;   body(Body, Column, 1199, S)
    ).

out(style(Out, _, _, _, _, _), Out).

line(Out, Column) :- nl(Out), tab(Out, Column).

control((_, _)).
control((_ ; _)).
control((_ -> _)).
control((_ *-> _)).

/* body(+Goal, +Indent, +Priority, +Style): a goal of a body, or a body. One
 * with an operator above Priority stands in parentheses of its own. */
body(Goal, Indent, Priority, S) :-
    out(S, Out),
    (   compound(Goal), whole(Goal, S) -> text(Goal, Priority, S)
    ;   Goal = (A, B), Priority >= 1000
    ->  opening(Goal, S, S1), conjunction(A, S1, B, S1, Indent)
    ;   alternatives(Goal)
    ->  write(Out, '(   '), alternative(Goal, Indent, S),
        line(Out, Indent), write(Out, ')')
    ;   Goal = (\+ Goal1)
    ->  write(Out, '\\+ '), Column is Indent+3,
        opening(Goal, S, S1), body(Goal1, Column, 900, S1)
    ;   above(Goal, Priority)
    ->  write(Out, '( '), Column is Indent+2, body(Goal, Column, 1200, S),
        line(Out, Indent), write(Out, ')')
    ;   goal(Goal, Priority, S)
    ).

/* A compound that is never taken apart. */
whole(Term, S) :- ( Term = '$VAR'(_) -> true ; again(Term, S) ).

alternatives((_ ; _)).
alternatives((_ -> _)).
alternatives((_ *-> _)).

/* conjunction(+First, +Style1, +Rest, +Style2, +Indent): (A,B),C is laid out as
 * A,(B,C), where an A that is a conjunction itself stays together. */
conjunction(First, S1, Rest, S2, Indent) :-
    (   First = (Goal, Next), \+ again(First, S1)
    ->  opening(First, S1, S3),
        conjunct(Goal, Indent, S3), conjunction(Next, S3, Rest, S2, Indent)
    ;   conjunct(First, Indent, S1),
        (   Rest = (A, B), \+ again(Rest, S2)
        ->  opening(Rest, S2, S3), conjunction(A, S3, B, S3, Indent)
        ;   body(Rest, Indent, 1000, S2)
        )
    ).

conjunct(Goal, Indent, S) :-
    body(Goal, Indent, 999, S),
    out(S, Out), write(Out, ','), line(Out, Indent).

/* The part after the ( of alternatives. In the last one, a -> (b -> c) is
 * written without a second pair of parentheses. */
alternative(Goal, Indent, S) :-
    out(S, Out), Column is Indent+4,
    (   Goal = (A ; B), \+ again(Goal, S)
    ->  opening(Goal, S, S1),
        (   arrow(A, If, Arrow, Then), \+ again(A, S1)
        ->  opening(A, S1, S2),
            condition(If, Arrow, Column, Indent, S2), body(Then, Column, 1050, S2)
        ;   body(A, Column, 1099, S1)
        ),
        line(Out, Indent), write(Out, ';   '),
        alternative(B, Indent, S1)
    ;   last_alternative(Goal, Column, 1100, Indent, S)
    ).

last_alternative(Goal, Column, Priority, Indent, S) :-
    (   arrow(Goal, If, Arrow, Then), \+ again(Goal, S)
    ->  opening(Goal, S, S1),
        condition(If, Arrow, Column, Indent, S1),
        last_alternative(Then, Column, 1050, Indent, S1)
    ;   body(Goal, Column, Priority, S)
    ).

condition(If, Arrow, Column, Indent, S) :-
    body(If, Column, 1049, S),
    out(S, Out), line(Out, Indent), write(Out, Arrow).

arrow((If -> Then), If, '->  ', Then).
arrow((If *-> Then), If, '*-> ', Then).

/* above(+Goal, +Priority): the name of Goal is an operator above Priority. */
above(Goal, Priority) :-
    functor(Goal, Name, _), operator(Name, _, P), P > Priority, !.

/* What is laid out depends on the operators of the module of the toplevel, and
 * how it is written on those of the module in the options. */
operator(Name, Type, Priority) :-
    atom(Name), '$current_typein_module'(Module), current_op(Priority, Type, Module:Name).

/* A goal with a control structure as goal argument has a line for each of its
 * arguments. One whose predicate is declared a meta predicate is written as an
 * argument is. */
goal(Goal, Priority, S) :-
    (   compound(Goal),
        ( arg(_, Goal, Arg), control(Arg) -> true ; Priority > 999, above(Goal, 999) ),
        declared(Goal, Specs, S)
    ->  compound_name_arguments(Goal, Name, Args),
        (   goal_argument(Args, Specs) -> opening(Goal, S, S1), call_lines(Name, Args, Specs, S1)
        ;   term(Goal, 999, S)
        )
    ;   term(Goal, Priority, S)
    ).

/* The declaration for a goal is looked up by its name and arity alone. */
declared(Goal, Specs, S) :-
    S = style(_, Module, _, _, _, _),
    general(Module:Goal, Head),
    predicate_property(Head, meta_predicate(Declaration)),
    Declaration =.. [_|Specs].

general(Module:Goal, Head) :-
    (   Goal = Inner:_ -> atom(Inner), general(Goal, Head)
    ;   compound_name_arity(Goal, Name, Arity), atom(Name), functor(Plain, Name, Arity), Head = Module:Plain
    ).

goal_argument([Arg|Args], [Spec|Specs]) :-
    (   integer(Spec), control(Arg) -> same_length(Args, Specs)
    ;   goal_argument(Args, Specs)
    ).

call_lines(Name, Args, Specs, S) :-
    out(S, Out),
    write_term(Out, Name, [quoted(true)]), write(Out, '('), line_position(Out, Column),
    argument_lines(Args, Specs, Column, S),
    write(Out, ')').

argument_lines([Arg|Args], Specs, Column, S) :-
    ( Specs = [Spec|Specs1] -> true ; Spec = ?, Specs1 = [] ),
    ( integer(Spec) -> body(Arg, Column, 999, S) ; term(Arg, 999, S) ),
    (   Args == [] -> true
    ;   out(S, Out), write(Out, ','), line(Out, Column),
        argument_lines(Args, Specs1, Column, S)
    ).

/* term(+Term, +Priority, +Style): a term is written as it is if it fits
 * between the cursor and the margin, if it begins a line, or if it has no form
 * with several lines. */
term(Term, Priority, S) :-
    (   ( \+ compound(Term) -> true ; whole(Term, S) ) -> text(Term, Priority, S)
    ;   Term = {}(Goal)
    ->  out(S, Out), line_position(Out, Column), opening(Term, S, S1),
        write(Out, '{ '), Column1 is Column+2, body(Goal, Column1, 1000, S1),
        line(Out, Column), write(Out, '}')
    ;   out(S, Out), line_position(Out, Column), Column > 0,
        \+ operator_term(Term),
        \+ fits(Term, Column, S)
    ->  opening(Term, S, S1), lines(Term, S1)
    ;   text(Term, Priority, S)
    ).

lines(Term, S) :-
    (   Term = [_|_] -> list(Term, S)
    ;   is_dict(Term) -> dict(Term, S)
    ;   compound_name_arguments(Term, Name, Args), Args \== []
    ->  call_lines(Name, Args, [], S)
    ;   text(Term, 999, S)
    ).

operator_term(Term) :-
    compound_name_arity(Term, Name, Arity), Name \== '[|]',
    operator(Name, Type, _), atom_length(Type, Length), Arity =:= Length-1, !.

list([First|Rest], S) :-
    out(S, Out), line_position(Out, Column), Inner is Column+2,
    write(Out, '[ '), term(First, 999, S),
    list_rest(Rest, Column, Inner, S),
    line(Out, Column), write(Out, ']').

list_rest(Rest, Column, Inner, S) :-
    (   Rest == [] -> true
    ;   Rest = [Next|Rest1], \+ again(Rest, S)
    ->  opening(Rest, S, S1),
        out(S, Out), write(Out, ','), line(Out, Inner), term(Next, 999, S1),
        list_rest(Rest1, Column, Inner, S1)
    ;   out(S, Out), line(Out, Column), write(Out, '| '), term(Rest, 999, S)
    ).

dict(Dict, S) :-
    dict_pairs(Dict, Tag, Pairs),
    out(S, Out), text(Tag, 0, S),
    line_position(Out, Column), Inner is Column+2,
    write(Out, '{ '), pairs(Pairs, Inner, S),
    line(Out, Column), write(Out, '}').

pairs([Key-Value|Pairs], Inner, S) :-
    out(S, Out),
    text(Key, 0, S), write(Out, ':'), term(Value, 999, S),
    (   Pairs == [] -> true
    ;   write(Out, ','), line(Out, Inner), pairs(Pairs, Inner, S)
    ).

text(Term, Priority, style(Out, _, Write, _, _, _)) :- write_term(Out, Term, [priority(Priority)|Write]).

/* fits(+Term, +Column, +Style): the text of Term, begun at Column, does not go
 * beyond the margin. A short text always fits. In a big clause the parts of the
 * term are counted first, which ends at the margin however big the term is. */
fits(Term, Column, style(_, _, _, Size, Measure, _)) :-
    Room is max(19, 78-Column),
    ( Measure == text -> true ; columns(Term, Room, _) ),
    write_length(Term, _, [max_length(Room)|Size]).

/* columns(+Term, +Room, -Left): a compound takes a column at least, and one for
 * each comma between its arguments. */
columns(Term, Room, Left) :-
    (   \+ compound(Term) -> Left = Room
    ;   Term = [First|Rest]
    ->  Room > 0, Room1 is Room-1, columns(First, Room1, Room2), columns(Rest, Room2, Left)
    ;   compound_name_arity(Term, _, Arity), Room1 is Room-max(1, Arity-1), Room1 >= 0,
        compound_name_arguments(Term, _, Args), all_columns(Args, Room1, Left)
    ).

all_columns([], Room, Room).
all_columns([Arg|Args], Room, Left) :- columns(Arg, Room, Room1), all_columns(Args, Room1, Left).

/* A term that contains itself would be laid out without end. So it is written
 * as it is where it is met again inside itself, or a little later if that is
 * further down than the terms that are kept: up to a hundred, for each depth
 * that is a multiple of Every. */
again(Term, style(_, _, _, _, _, open(_, _, Terms))) :- member(Open, Terms), same_term(Open, Term), !.

opening(_, S, S1) :- S = style(_, _, _, _, _, finite), !, S1 = S.
opening(Term, style(Out, Module, Write, Size, Measure, open(N0, Every0, Terms0)),
        style(Out, Module, Write, Size, Measure, open(N, Every, Terms))) :-
    N is N0+1,
    (   N mod Every0 =\= 0 -> Every = Every0, Terms = Terms0
    ;   N < 100*Every0 -> Every = Every0, Terms = [Term|Terms0]
    ;   Every is 2*Every0, every_second([Term|Terms0], Terms)
    ).

every_second([Term, _|Terms], [Term|Terms1]) :- !, every_second(Terms, Terms1).
every_second(Terms, Terms).
