/* Classify source spans from the reader's term layout. Positions are
 * character offsets. Looking at a directive never executes its body. */
:- module(prolog_colour, [prolog_colourise_query/3, prolog_colourise_term/4,
                           prolog_colourise_stream/3, prolog_colourise_stream/4,
                           syntax_colour/2, syntax_message//1]).
:- meta_predicate prolog_colourise_query(+,+,3), prolog_colourise_term(+,+,3,+),
                  prolog_colourise_stream(+,+,3), prolog_colourise_stream(+,+,3,+).
:- autoload(library(lists), [memberchk/2]).
:- autoload(library(assoc), [empty_assoc/1, put_assoc/4, get_assoc/3]).
:- autoload(library(option), [option/2, option/3]).
:- autoload(library(error), [instantiation_error/1]).
:- autoload(library(modules), [in_temporary_module/3]).
:- autoload(library(prolog_code), [extend_goal/3, pi_head/2]).
:- autoload(library(prolog_xref), [xref_module/2, xref_defined/3, xref_exported/2,
                                    xref_source_file/4]).
:- multifile vararg_goal_classification/3, style/2, message//1.

context(Source, Module) :-
    (   atom(Source), current_module(Source) -> Module = Source
    ;   xref_module(Source, M) -> Module = M
    ;   Module = user
    ).

% A query belongs to a source that is known. Of a list it is the first one.
prolog_colourise_query(Text, Source0, Callback) :-
    ( Source0 = [Source|_] -> true ; Source = Source0 ),
    ( ( var(Source) ; Source == [] ) -> instantiation_error(Source) ; context(Source, M) ),
    C = colours(Callback, Source, M, _, _),
    catch(read_term_from_atom(Text, Goal, [module(M), subterm_positions(P),
          singletons(S), variable_names(Names), comments(Comments)]),
          error(syntax_error(Reason),Where), Error=problem(Reason,Where)),
    (   nonvar(Error)
    ->  string_length(Text, End), problem(C, Error, 0, End, _)
    ;   variables(C, S, Names, []), comments(Comments, C),
        ( Goal == end_of_file -> true ; body(Goal, P, C) )
    ).

prolog_colourise_term(In, Source, Callback, Options) :-
    option(subterm_positions(P), Options, _),
    context(Source, M), one(In, Callback, Source, M, M, single(P), Options, _).

prolog_colourise_stream(In, Source, Callback) :-
    prolog_colourise_stream(In, Source, Callback, []).
prolog_colourise_stream(In, Source, Callback, Options) :-
    option(operators(Ops), Options, []), context(Source, M),
    ( nonvar(In), is_stream(In) -> true ; at_end_of_stream(In) ),    % the error for what is no stream
    (   Ops == []
    ->  scan(In,Callback,Source,M,M)
    ;   scoped(In,Callback,Source,M,Ops)
    ).

% Only the reader sees source declarations. Even a callback running
% between declarations must keep the original interpretation.
scoped(In,F,Source,M,Ops) :-
    in_temporary_module(Reader, true,
        prolog_colour:scoped_scan(In,F,Source,M,Reader,Ops)).

scoped_scan(In,F,Source,M,Reader,Ops) :-
    setup_call_cleanup(add_import_module(Reader,M,start),
        ( initial_ops(Ops,Reader), scan(In,F,Source,M,Reader) ),
        delete_import_module(Reader,M)).

initial_ops([], _).
initial_ops([op(P,T,Names)|Ops], M) :-
    names(Names,P,T,M), initial_ops(Ops,M).

names(Names,P,T,M) :-
    (   is_list(Names) -> names_list(Names,P,T,M)
    ;   atom(Names) -> op(P,T,M:Names)
    ;   true
    ).
names_list([], _, _, _).
names_list([X|Xs], P, T, M) :- names(X,P,T,M), names_list(Xs,P,T,M).

scan(In, F, Source, M, Reader) :-
    one(In, F, Source, M, Reader, stream, [], Term),
    (   Term == end_of_file -> true
    ;   nonvar(Term), Term = (:- op(P,T,N)), ground(op(P,T,N)),
        integer(P), between(0,1200,P), memberchk(T,[fx,fy,xf,yf,xfx,xfy,yfx])
    ->  ( M == Reader
        -> scoped(In,F,Source,M,[op(P,T,N)])
        ;  names(N,P,T,Reader), scan(In,F,Source,M,Reader) )
    ;   scan(In,F,Source,M,Reader)
    ).

one(In, Callback, Source, M, Reader, Kind, Options, Term) :-
    C = colours(Callback, Source, M, _, _), character_count(In, Start),
    catch(read_term(In, Term, [module(Reader), subterm_positions(P), singletons(S),
          variable_names(Names), comments(Comments)]),
          error(syntax_error(Reason), Where), Error=problem(Reason, Where)),
    (   nonvar(Error)
    ->  character_count(In, End),
        ( Kind = single(_) -> emit(C,range,Start,End) ; true ),
        problem(C, Error, Start, End, P), ( End =< Start -> Term = end_of_file ; true )
    ;   variables(C, S, Names, Options),
        ( Kind = single(_) -> span(C,range,P) ; true ),
        comments(Comments, C),
        ( Term == end_of_file -> true
        ; sentence(Term, P, C), arg(2, P, Stop), call(Callback, fullstop, Stop, 1) )
    ),
    ( Kind = single(P1) -> P1 = P ; true ).

problem(colours(F,_,_,_,_), problem(Reason,Where), Start, End, error_position(Start,End,At)) :-
    ( Where = string(_,I) -> At = I ; Where = stream(_,_,_,I) -> At = I ; At = Start ),
    message_to_string(error(syntax_error(Reason),_), Text),
    call(F, syntax_error(Text,Start-End), At, 1).

comments([], _).
comments([Position-Text|Rest], C) :-
    stream_position_data(char_count, Position, Start), string_length(Text, N),
    ( sub_string(Text,0,1,_,"%") -> Kind = line ; Kind = block ),
    End is Start+N+1, emit(C,comment(Kind),Start,End), comments(Rest,C).

variables(colours(_,_,_,Singles,Current), S, Names, Options) :-
    empty_assoc(Empty), singletons(S, Empty, Singles),
    ( option(current_variable(Name),Options), memberchk(Name=X,Names) -> Current = X ; true ).
singletons([], Map, Map).
singletons([Name=X|Xs], A, Out) :-
    ( sub_atom(Name,0,1,_,'_') -> B = A ; put_assoc(X,A,true,B) ),
    singletons(Xs, B, Out).

emit(colours(F,_,_,_,_), Class, Start, End) :- N is End-Start, call(F, Class, Start, N).
span(C, Class, P) :- arg(1,P,A), arg(2,P,B), emit(C,Class,A,B).
name_span(C, Class, P) :-
    ( P = term_position(_,_,A,B,_) -> emit(C,Class,A,B) ; span(C,Class,P) ).

sentence(Term, P, C) :-
    (   var(Term) -> span(C,instantiation_error,P)
    ;   Term = (:- G), P = term_position(_,_,_,_,[Q])
    ->  span(C,directive,P), name_span(C,neck(directive),P), body(G,Q,C)
    ;   Term = (H :- B), P = term_position(_,_,_,_,[PH,PB])
    ->  span(C,clause,P), name_span(C,neck(:-),P), head(H,PH,C), body(B,PB,C)
    ;   Term = (H --> B), P = term_position(_,_,_,_,[PH,PB])
    ->  span(C,grammar_rule,P), name_span(C,neck(-->),P),
        extend_goal(H,[_,_],Full), head(Full,PH,C), span(C,dcg,PB), walk(dcg,B,PB,C)
    ;   Term = (_,_)
    ->  span(C,term,P), name_span(C,error,P), arguments(Term,P,term,C)
    ;   span(C,clause,P), head(Term,P,C)
    ).

head(H,P,C) :-
    C = colours(_,Source,_,_,_),
    (   var(H) -> span(C,instantiation_error,P)
    ;   ( xref_exported(Source,H) -> Kind = exported ; Kind = unreferenced ),
        span(C,head_term(Kind,H),P), name_span(C,head(Kind,H),P),
        arguments(H,P,term,C)
    ).
body(G,P,C) :- span(C,body,P), walk(goal,G,P,C).

/* The same subterm can name a function, predicate or constructor. Its
 * parent determines which interpretation descends to its children. */
walk(Role, T, P, C) :-
    (   P = parentheses_term_position(_,_,Inner)
    ->  span(C,parentheses,P), walk(Role,T,Inner,C)
    ;   Role == goal -> goal(T,P,P,local,C)
    ;   Role == meta_goal, nonvar(T) -> goal(T,P,P,nested,C)
    ;   Role == file -> file_spec(T,P,C)
    ;   Role == identifier
    ->  ( P = list_position(_,_,Items,Tail)
        -> span(C,list,P), elements(Items,T,Tail,identifier,C)
        ;  span(C,identifier,P) )
    ;   Role = imports(Spec), P = list_position(_,_,Items,Tail)
    ->  span(C,list,P), elements(Items,T,Tail,imported(Spec),C)
    ;   Role = imported(Spec), nonvar(T) -> import_item(T,Spec,P,C)
    ;   Role == predicates, nonvar(T) -> indicator(T,P,C)
    ;   Role == clause, nonvar(T)
    ->  ( T = (H :- B), P = term_position(_,_,_,_,[PH,PB])
        -> walk(goal,H,PH,C), body(B,PB,C)
        ;  walk(goal,T,P,C) )
    ;   var(T)
    ->  C = colours(_,_,_,Singles,Current),
        ( T == Current -> Class = current_variable
        ; get_assoc(T,Singles,_) -> Class = singleton
        ; Class = var ),
        span(C,Class,P)
    ;   T == [] -> span(C,empty_list,P)
    ;   P = list_position(_,_,Items,Tail)
    ->  ( Role == dcg -> Class = dcg(terminal) ; Class = list ),
        span(C,Class,P), elements(Items,T,Tail,term,C)
    ;   P = dict_position(_,B,A,E,Pairs)
    ->  span(C,dict,P), is_dict(T,Tag),
        ( var(Tag) -> Kind=var ; Kind=dict_tag ), emit(C,Kind,A,E),
        Start is E+1, emit(C,dict_content,Start,B), fields(Pairs,T,C)
    ;   P = brace_term_position(_,_,Inner)
    ->  span(C,brace_term,P), arg(1,T,X),
        ( Role == dcg -> body(X,Inner,C) ; walk(term,X,Inner,C) )
    ;   integer(T) -> span(C,int,P)
    ;   float(T) -> span(C,float,P)
    ;   string(T) -> span(C,string,P)
    ;   number(T) -> span(C,rational(T),P)
    ;   compound(T), functor(T,'.',2)
    ->  name_span(C,functor,P), arguments(T,P,term,C)
    ;   Role == arithmetic
    ->  ( current_arithmetic_function(T) -> Class=function ; Class=no_function ),
        name_span(C,Class,P), arguments(T,P,arithmetic,C)
    ;   Role == dcg
    ->  extend_goal(T,[_,_],Call), goal(Call,P,P,local,C)
    ;   atom(T) -> span(C,atom,P)
    ;   name_span(C,functor,P), arguments(T,P,term,C)
    ).

elements([], Tail, P, Role, C) :- ( P == none -> true ; walk(Role,Tail,P,C) ).
elements([P|Ps], [X|Xs], Tail, Role, C) :-
    walk(Role,X,P,C), elements(Ps,Xs,Tail,Role,C).

file_spec(Spec,P,C) :-
    C = colours(_,Src,_,_,_),
    (   var(Spec) -> span(C,instantiation_error,P)
    ;   P = list_position(_,_,Items,Tail)
    ->  span(C,list,P), elements(Items,Spec,Tail,file,C)
    ;   ground(Spec), catch(xref_source_file(Spec,File,Src,[silent(true)]),error(_,_),fail)
    ->  span(C,file(File),P)
    ;   span(C,nofile,P)
    ).

import_item(Item, Spec, P, C) :-
    C = colours(_,Src,M,_,_),
    (   Item = as(PI,Alias), atom(Alias), ground(PI),
        P = term_position(_,_,_,_,[Left,Right]), ground(Spec),
        catch(xref_source_file(Spec,File,Src,[silent(true)]),error(_,_),fail),
        catch(pi_head(PI,H),error(_,_),fail)
    ->  functor(H,_,A), functor(G,Alias,A), classification(G,M,Src,local,Kind),
        span(C,goal(imported(File),H),Left), span(C,goal(Kind,G),Right), name_span(C,keyword(as),P)
    ;   ground(Item), catch(pi_head(Item,Goal),error(_,_),fail),
        xref_defined(Src,Goal,imported(File))
    ->  span(C,goal(imported(File),Goal),P)
    ;   span(C,undefined_import,P)
    ).

indicator(Spec,P,C) :-
    (   Spec = (_,_)
    ->  arguments(Spec,P,predicates,C)
    ;   P = list_position(_,_,Items,Tail)
    ->  span(C,list,P), elements(Items,Spec,Tail,predicates,C)
    ;   P = term_position(_,_,_,_,[PL,PR]),
        ( Spec = Name/N ; Spec = Name//N ), atom(Name), integer(N), N >= 0,
        catch(pi_head(Spec,G),error(_,_),fail)
    ->  C = colours(_,Src,M,_,_), classification(G,M,Src,local,Kind),
        span(C,predicate_indicator(Kind,G),P), span(C,goal(Kind,G),PL),
        name_span(C,predicate_indicator,P), span(C,arity,PR)
    ;   walk(term,Spec,P,C)
    ).

fields([], _, _).
fields([key_value_position(_,_,A,B,K,PK,PV)|Ps], T, C) :-
    span(C,dict_key,PK), emit(C,dict_sep,A,B), get_dict(K,T,V),
    walk(term,V,PV,C), fields(Ps,T,C).

goal(G, P, Whole, Scope, C) :-
    C = colours(F,Src,M,Single,Current),
    (   nonvar(G), G = Module:Target, P = term_position(_,_,_,_,[PM,PT])
    ->  span(C,module(Module),PM), name_span(C,functor,P),
        goal(Target,PT,Whole,external,colours(F,Src,Module,Single,Current))
    ;   P = list_position(A,B,Items,Tail)
    ->  span(C,goal_term(built_in,G),P), Last is B-1,
        call(F,goal(built_in,G),A,1), call(F,goal(built_in,G),Last,1),
        elements(Items,G,Tail,file,C)
    ;   nonvar(G), G = op(Priority,Type,Names), P = term_position(_,_,_,_,[PP,PT,PN])
    ->  name_span(C,goal(built_in,op(Names,Type,Priority)),P),
        walk(term,Priority,PP,C), span(C,op_type(Type),PT), walk(identifier,Names,PN,C)
    ;   nonvar(G), functor(G, Name, _), control(Name)
    ->  ( Scope == nested
        -> span(C,goal_term(built_in,G),Whole), name_span(C,goal(built_in,G),P)
        ;  name_span(C,control,P) ),
        arguments(G,P,goal,C)
    ;   classification(G, M, Src, Scope, Class),
        span(C,goal_term(Class,G),Whole), name_span(C,goal(Class,G),P),
        (   compound(G), ( G = use_module(Spec,_) ; G = reexport(Spec,_) )
        ->  arguments(G,P,roles(file,imports(Spec)),C)
        ;   compound(G), functor(G,Op,N), special(Op,N,Mode)
        ->  arguments(G,P,Mode,C)
        ;   compound(G), atom(M), predicate_property(M:G,meta_predicate(Spec))
        ->  arguments(G,P,meta(Spec),C)
        ;   arguments(G,P,term,C)
        )
    ).

control(',').
control(';').
control('->').
control('*->').
control('\\+').
special(is,2,roles(term,arithmetic)).
special(Op,2,arithmetic) :- arithmetic_goal(Op).
special(Op,1,predicates) :-
    memberchk(Op,[(dynamic),(discontiguous),(multifile),(public),(thread_local),(table)]).
special(Op,_,roles(file,term)) :-
    memberchk(Op,[use_module,consult,ensure_loaded,include,reexport,load_files]).
special(Op,_,roles(clause,term)) :-
    memberchk(Op,[assert,asserta,assertz,retract,retractall,clause]).

arithmetic_goal(=:=).
arithmetic_goal(=\=).
arithmetic_goal(<).
arithmetic_goal(>).
arithmetic_goal(=<).
arithmetic_goal(>=).

classification(G, M, Src, Scope, Class) :-
    (   var(G) -> Class = meta
    ;   \+ callable(G) -> Class = not_callable
    ;   Scope == external
    ->  context(Src, Original), classification(G, Original, Src, local, Here),
        (   Here \== undefined -> Class = Here
        ;   atom(M), predicate_property(M:G,exported) -> Class = extern(M,public)
        ;   atom(M), predicate_property(M:G,defined) -> Class = extern(M,private)
        ;   Class = extern(M,unknown)
        )
    ;   predicate_property(M:G,built_in) -> Class = built_in
    ;   xref_defined(Src,G,Definition) -> Class = Definition
    ;   functor(G,N,A), vararg_goal_classification(N,A,Custom) -> Class = Custom
    ;   predicate_property(M:G,autoload(File)) -> Class = autoload(File)
    ;   predicate_property(M:G,file(File)), predicate_property(M:G,line_count(Line))
    ->  ( predicate_property(M:G,dynamic) -> Type = (dynamic) ; Type = static ),
        Class = global(Type,File:Line)
    ;   predicate_property(M:G,defined) -> Class = local
    ;   Class = undefined
    ).

arguments(T, P, Mode, C) :-
    ( P = term_position(_,_,_,_,Ps) -> children(Ps,1,T,Mode,C) ; true ).
children([], _, _, _, _).
children([P|Ps], I, T, Mode, C) :-
    arg(I,T,X),
    (   Mode = meta(Spec)
    ->  ( arg(I,Spec,0) -> Role = meta_goal ; Role = term )
    ;   Mode = roles(First,Rest)
    ->  ( I == 1 -> Role = First ; Role = Rest )
    ;   Role = Mode
    ),
    walk(Role,X,P,C), J is I+1, children(Ps,J,T,Mode,C).

% A program can add to both with style/2 and message//1.
syntax_colour(Class, Attributes) :- style(Class, Attributes).
syntax_colour(Class, Attributes) :- colours(Class, Attributes).

colours(goal(built_in,_), [colour(blue)]).
colours(goal(imported(_),_), [colour(blue)]).
colours(goal(autoload(_),_), [colour(navy_blue)]).
colours(goal(global,_), [colour(navy_blue)]).
colours(goal(global(dynamic,_),_), [colour(magenta)]).
colours(goal(global(_,_),_), [colour(navy_blue)]).
colours(goal(undefined,_), [colour(red)]).
colours(goal(thread_local(_),_), [colour(magenta),underline(true)]).
colours(goal(dynamic(_),_), [colour(magenta)]).
colours(goal(multifile(_),_), [colour(navy_blue)]).
colours(goal(expanded,_), [colour(blue),underline(true)]).
colours(goal(extern(_),_), [colour(blue),underline(true)]).
colours(goal(extern(_,private),_), [colour(red)]).
colours(goal(extern(_,public),_), [colour(blue)]).
colours(goal(recursion,_), [underline(true)]).
colours(goal(meta,_), [colour(red4)]).
colours(goal(foreign(_),_), [colour(darkturquoise)]).
colours(goal(local(_),_), []).
colours(goal(constraint(_),_), [colour(darkcyan)]).
colours(goal(not_callable,_), [background(orange)]).
colours(function, [colour(blue)]).
colours(no_function, [colour(red)]).
colours(option_name, [colour('#3434ba')]).
colours(no_option_name, [colour(red)]).
colours(neck(_), [bold(true)]).
colours(head(exported,_), [colour(blue),bold(true)]).
colours(head(public(_),_), [colour('#016300'),bold(true)]).
colours(head(extern(_),_), [colour(blue),bold(true)]).
colours(head(dynamic,_), [colour(magenta),bold(true)]).
colours(head(multifile(_),_), [colour(navy_blue),bold(true)]).
colours(head(unreferenced,_), [colour(red),bold(true)]).
colours(head(hook,_), [colour(blue),underline(true)]).
colours(head(meta,_), []).
colours(head(constraint(_),_), [colour(darkcyan),bold(true)]).
colours(head(imported(_),_), [colour(darkgoldenrod4),bold(true)]).
colours(head(built_in,_), [background(orange),bold(true)]).
colours(head(iso,_), [background(orange),bold(true)]).
colours(head(def_iso,_), [colour(blue),bold(true)]).
colours(head(def_swi,_), [colour(blue),bold(true)]).
colours(head(test,_), [colour('#01bdbd'),bold(true)]).
colours(head(_,_), [bold(true)]).
colours(rule_condition, [background('#d4ffe3')]).
colours(module(_), [colour(dark_slate_blue)]).
colours(comment(_), [colour(dark_green)]).
colours(directive, [background(grey90)]).
colours(method(_), [bold(true)]).
colours(var, [colour(red4)]).
colours(singleton, [bold(true),colour(red4)]).
colours(unbound, [colour(red),bold(true)]).
colours(quoted_atom, [colour(navy_blue)]).
colours(string, [colour(navy_blue)]).
colours(rational(_), [colour(steel_blue)]).
colours(codes, [colour(navy_blue)]).
colours(chars, [colour(navy_blue)]).
colours(nofile, [colour(red)]).
colours(file(_), [colour(blue),underline(true)]).
colours(file_no_depend(_), [colour(blue),underline(true),background(pink)]).
colours(directory(_), [colour(blue)]).
colours(class(built_in,_), [colour(blue),underline(true)]).
colours(class(library(_),_), [colour(navy_blue),underline(true)]).
colours(class(local(_,_,_),_), [underline(true)]).
colours(class(user(_),_), [underline(true)]).
colours(class(user,_), [underline(true)]).
colours(class(undefined,_), [colour(red),underline(true)]).
colours(prolog_data, [colour(blue),underline(true)]).
colours(flag_name(_), [colour(blue)]).
colours(known_flag_name(_), [colour(blue),background(pink)]).
colours(no_flag_name(_), [colour(red)]).
colours(unused_import, [colour(blue),background(pink)]).
colours(undefined_import, [colour(red)]).
colours(constraint(_), [colour(darkcyan)]).
colours(keyword(_), [colour(blue)]).
colours(identifier, [bold(true)]).
colours(delimiter, [bold(true)]).
colours(expanded, [colour(blue),underline(true)]).
colours(hook(_), [colour(blue),underline(true)]).
colours(op_type(_), [colour(blue)]).
colours(qq_type, [bold(true)]).
colours(qq(_), [colour(blue),bold(true)]).
colours(qq_content(_), [colour(red4)]).
colours(dict_tag, [bold(true)]).
colours(dict_key, [bold(true)]).
colours(dict_function(_), [colour(navy_blue)]).
colours(dict_return_op, [colour(blue)]).
colours(hook, [colour(blue),underline(true)]).
colours(dcg_right_hand_ctx, [background('#d4ffe3')]).
colours(error, [background(orange)]).
colours(type_error(_), [background(orange)]).
colours(domain_error(_), [background(orange)]).
colours(syntax_error(_,_), [background(orange)]).
colours(instantiation_error, [background(orange)]).
colours(decl_option(_), [bold(true)]).
colours(table_mode(_), [bold(true)]).
colours(macro(_), [colour(blue),underline(true)]).

syntax_message(Class) --> message(Class).
syntax_message(Class) --> { about(Class, Message) }, [Message].
syntax_message(goal(Kind,G)) -->
    { pi_head(PI,G), term_string(PI,Name) },
    ['Call to ~q'-Name], call_of_kind(Kind).

about(qq(_), 'Quasi quote delimiter').
about(qq_type, 'Quasi quote type term').
about(qq_content(Syntax), 'Quasi quote content (~w syntax)'-[Syntax]).
about(goal(meta,_), 'Meta call').
about(goal(not_callable,_), 'Goal is not callable (type error)').
about(goal(expanded,_), 'Expanded goal').
about(ext_quant, 'Existential quantification operator').
about(neck(-->), 'Grammar rule').
about(rule_condition, 'Guard').
about(module(Module), 'Module ~w'-[Module]).
about(rational(Number), 'Rational number ~w'-[Number]).
about(class(Kind,Class), 'XPCE ~w class ~q'-[Kind,Class]).
about(flag_name(Flag), 'Prolog flag ~w'-[Flag]).
about(known_flag_name(Flag), 'Prolog flag ~w (not set; known)'-[Flag]).
about(no_flag_name(Flag), 'Prolog flag ~w (not set)'-[Flag]).
about(dict_return_op, ':= separates function from return value').
about(decl_option(_), 'Predicate property').
about(macro(Text), 'Macro indicator (expands to ~s)'-[Text]).

call_of_kind(undefined) --> [' (undefined)'].
call_of_kind(imported(From)) --> [' (imported from ~q)'-[From]].
call_of_kind(global) --> [' (Auto-imported from module user)'].
call_of_kind(global(Type,File:Line)) --> [' (~w in user module from '-[Type], url(File:Line), ')'].
call_of_kind(recursion) --> [' (recursive call)'].
call_of_kind(extern(_)) --> [' (cross-module call)'].
call_of_kind(extern(_,private)) --> [' (WARNING: private predicate)'].
call_of_kind(extern(_,public)) --> [' (public predicate)'].
call_of_kind(Kind) --> [' (~p)'-[Kind]].
