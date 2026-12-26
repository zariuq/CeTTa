/* Compound terms with named fields. A directive record/1 says which fields a record has, and the text
 * in which it stands gets the predicates that make, read, test and change such records. */
:- module(record, [record/1, current_record/2, current_record_predicate/2, op(1150, fx, record)]).
:- autoload(library(error), [must_be/2, type_error/2, instantiation_error/1]).
:- autoload(library(lists), [append/3, member/2, nth1/3]).
:- meta_predicate record(:), current_record(?, :), current_record_predicate(?, :).

/* declared(Name, Module, Declaration): a directive, as a clause of the text it stands in, so that it
 * goes with the text. */
:- multifile declared/3.
:- dynamic declared/3.

record(Spec) :-
    strip_module(Spec, Module, Declarations),
    (   '$own_directive'(record(_)) -> true
    ;   throw(error(context_error(nodirective, record(Declarations)), _))
    ),
    declare(Declarations, Module).

declare(Declaration, _) :- var(Declaration), !, instantiation_error(Declaration).
declare((A, B), Module) :- !, declare(A, Module), declare(B, Module).
declare(Declaration, Module) :-
    must_be(callable, Declaration), Declaration =.. [Name|Specs],
    fields(Specs, Module, Fields), predicates(Name, Fields, Clauses),
    compile_aux_clauses([(record):declared(Name, Module, Declaration)|Clauses]).

/* A field is Name:Type=Default. Without a type it can be anything, without a default it is unbound. */
fields([], _, []).
fields([Spec|Specs], Module, [field(Name, Type, Default)|Fields]) :-
    ( nonvar(Spec), Spec = (Spec1=Default) -> true ; Spec1 = Spec ),
    ( nonvar(Spec1), Spec1 = Name:Type0 -> true ; Name = Spec1, Type0 = any ),
    must_be(atom, Name), type_of(Type0, Module, Type), fields(Specs, Module, Fields).

/* A type that library(error) does not know is another record. */
type_of(Type, _, any) :- ( var(Type) ; Type == any ), !.
type_of(record(Spec), Module, record(M:Name)) :- !,
    strip_module(Module:Spec, M, Name), must_be(atom, Name).
type_of(Type, Module, Known) :-
    (   catch(must_be(Type, _), error(Error, _), true), Error == existence_error(type, Type)
    ->  must_be(atom, Type), Known = record(Module:Type)
    ;   Known = type(Type)
    ).

/* ----- The predicates of a record ----- */

predicates(Name, Fields, Clauses) :-
    length(Fields, Arity), values(Fields, Defaults), Record0 =.. [Name|Defaults],
    names(Name, [is_-'', default_-'', make_-'', set_-'_fields', set_-'_field'],
        [Is, Default, Make, SetAll, SetOne]),
    DefaultHead =.. [Default, Record0], is_clause(Name, Is, Fields, IsClause),
    DefaultGoal =.. [Default, Record1], SetGoal =.. [SetAll, Given, Record1, Record, Rest],
    Make2 =.. [Make, Given, Record], Make3 =.. [Make, Given, Record, []],
    MakeHead =.. [Make, Given, Record, Rest],
    Set3 =.. [SetAll, Given, Record1, Record], Set4 =.. [SetAll, Given, Record1, Record, []],
    SetNone =.. [SetAll, [], Record, Record, []],
    SetHead =.. [SetAll, [Field|More], Record1, Record, Rest],
    SetField =.. [SetOne, Field, Record1, Record2], SetMore =.. [SetAll, More, Record2, Record, Rest],
    SetOthers =.. [SetAll, More, Record1, Record, Rest1],
    clauses_of(Fields, 1, Arity, Name, SetOne, Data, FieldClauses, SetOnes),
    append([Data, FieldClauses, SetOnes], OfFields),
    Clauses = [ DefaultHead, IsClause, (Make2 :- Make3), (MakeHead :- DefaultGoal, SetGoal),
        (Set3 :- Set4), SetNone,
        (SetHead :- ( SetField -> SetMore ; Rest = [Field|Rest1], SetOthers ))|OfFields ].

values([], []).
values([field(_, _, Default)|Fields], [Default|Defaults]) :- values(Fields, Defaults).

names(_, [], []).
names(Name, [Before-Behind|Parts], [Atom|Atoms]) :-
    atomic_list_concat([Before, Name, Behind], Atom), names(Name, Parts, Atoms).

is_clause(Name, Is, Fields, (Head :- Body)) :-
    Head =.. [Is, Record],
    (   Fields == [] -> Body = (Record == Name)
    ;   length(Fields, Arity), length(Values, Arity), Pattern =.. [Name|Values],
        tests(Fields, Values, Tests), Body = ( compound(Record), Record = Pattern, Tests )
    ).
tests([], [], true).
tests([field(_, Type, _)|Fields], [Value|Values], Tests) :-
    tests(Fields, Values, Tests0),
    (   Type == any -> Tests = Tests0
    ;   test(Type, Value, Test), ( Tests0 == true -> Tests = Test ; Tests = (Test, Tests0) )
    ).

test(record(Module:Name), Value, Test) :-
    atom_concat(is_, Name, Is), Plain =.. [Is, Value], in_module(Module, Plain, Test).
test(type(Type), Value, Test) :-
    ( simple(Type) -> Test =.. [Type, Value] ; Test = error:is_of_type(Type, Value) ).
simple(Type) :-
    memberchk(Type, [atom, integer, float, number, atomic, callable, compound, string, rational]).

/* A goal of the text itself needs no module. */
in_module(Module, Goal0, Goal) :-
    ( prolog_load_context(module, Module) -> Goal = Goal0 ; Goal = Module:Goal0 ).

/* What a new value has to be before it gets into a record. */
checked(any, _, true).
checked(type(Type), Value, Check) :-
    (   simple(Type) -> Test =.. [Type, Value], Check = ( Test -> true ; error:must_be(Type, Value) )
    ;   Check = error:must_be(Type, Value)
    ).
checked(record(Spec), Value, ( Test -> true ; (record):no_record(Value, Spec) )) :-
    test(record(Spec), Value, Test).
no_record(Value, _) :- var(Value), !, instantiation_error(Value).
no_record(Value, Spec) :- type_error(record(Spec), Value).

/* The clauses of each field: those of NAME_data/3, those of set_NAME_field/3, and the others. */
clauses_of([], _, _, _, _, [], [], []).
clauses_of([field(Field, Type, _)|Fields], I, Arity, Name, SetOne, [Data|Datas], Clauses, [One|Ones]) :-
    length(Olds, Arity), Old =.. [Name|Olds], nth1(I, Olds, Value0, Others),
    nth1(I, News, Value, Others), New =.. [Name|News],
    atomic_list_concat([Name, '_data'], DataName), Data =.. [DataName, Field, Old, Value0],
    names_of(Name, Field, Get, Set, NbSet), GetHead =.. [Get, Old, Value0],
    SetHead3 =.. [Set, Value, Old, New], SetHead2 =.. [Set, Value, Record],
    NbHead =.. [NbSet, Value, Record],
    Given =.. [Field, Value], OneHead =.. [SetOne, Given, Old, New],
    checked(Type, Value, Check), with(Check, true, Body3),
    clause_of(SetHead3, Body3, Clause3), clause_of(OneHead, Body3, One),
    with(Check, (record):assign(I, Record, Value), Body2),
    with(Check, (record):assign_for_good(I, Record, Value), BodyNb),
    Clauses = [GetHead, Clause3, (SetHead2 :- Body2), (NbHead :- BodyNb)|Clauses1],
    I1 is I+1, clauses_of(Fields, I1, Arity, Name, SetOne, Datas, Clauses1, Ones).

/* The predicates of one field. */
names_of(Name, Field, Get, Set, NbSet) :-
    atomic_list_concat([Name, '_', Field], Get), atomic_list_concat([set_, Field, '_of_', Name], Set),
    atom_concat(nb_, Set, NbSet).

with(true, Goal, Goal) :- !.
with(Check, true, Check) :- !.
with(Check, Goal, (Check, Goal)).
clause_of(Head, true, Head) :- !.
clause_of(Head, Body, (Head :- Body)).

/* Programs run faster as long as nothing in them assigns arguments of terms. Only those that call
 * these predicates do, so the goal is made when it is needed. */
assign(I, Record, Value) :- atom_concat(set, arg, Name), call(Name, I, Record, Value).
assign_for_good(I, Record, Value) :- atom_concat(nb_set, arg, Name), call(Name, I, Record, Value).

/* ----- Which records there are ----- */

current_record(Name, Module:Declaration) :- declared(Name, Module, Declaration).

current_record_predicate(Record, Module:Indicator) :-
    declared(Record, Module, Declaration), Declaration =.. [Name|Specs],
    indicators(Name, Specs, Indicators),
    ( ground(Indicator) -> memberchk(Indicator, Indicators) ; member(Indicator, Indicators) ).

indicators(Name, Specs, Indicators) :-
    names(Name, [is_-'', default_-'', make_-'', ''-'_data', set_-'_fields', set_-'_field'],
        [Is, Default, Make, Data, SetAll, SetOne]),
    of_fields(Specs, Name, OfFields),
    append([Is/1, Default/1, Make/2, Make/3, Data/3, SetAll/3, SetAll/4, SetOne/3], OfFields,
        Indicators).
of_fields([], _, []).
of_fields([Spec|Specs], Name, [Get/2, Set/2, Set/3, NbSet/2|Indicators]) :-
    ( Spec = (Spec1=_) -> true ; Spec1 = Spec ), ( Spec1 = Field:_ -> true ; Field = Spec1 ),
    names_of(Name, Field, Get, Set, NbSet), of_fields(Specs, Name, Indicators).
