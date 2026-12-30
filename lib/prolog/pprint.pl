/* Indent a term at argument boundaries. The normal term writer handles
 * quoting, variable names, operator precedence and portrayed fragments.
 * Capture residual goals and assign their variables together with the term. */
:- module(prolog_pretty_print, [print_term/2]).
:- use_module(library(system/output), ['$layout_output'/5]).
:- autoload(library(lists), [memberchk/2]).
:- autoload(library(option), [option/2,option/3,merge_options/3,select_option/4]).
:- autoload(library(error), [must_be/2]).

/* The options besides write_options are for the layout. The dict sees that each has one value and
 * comes once. */
print_term(Term,Options0) :-
    select_option(write_options(User),Options0,Options1,[]),
    merge_options(Options1,[],Options),dict_create(_,options,[write_options(User)|Options]),
    option(output(Out),Options,user_output),
    ( var(Out) -> stream_property(Out,alias(user_output)) ; true ),
    option(right_margin(Right),Options,_),
    ( var(Right) -> margin(Out,Right) ; true ),
    position(Out,0,Column),option(left_margin(Left),Options,Column),
    option(tab_width(Tab),Options,8),
    option(indent_arguments(Indent),Options,auto),
    option(auto_indent_arguments(Auto),Options,4),
    (   option(ignore_ops(Ignore),User) -> true
    ;   option(operators(Ops),Options,true),must_be(boolean,Ops),
        ( Ops==false -> Ignore=true ; Ignore=false )
    ),
    merge_options(User,[numbervars(true),quoted(true),portray(true),ignore_ops(Ignore)],All),
    select_option(priority(P),All,Write,1200),
    copy_term(Term,Copy,Goals),
    numbervars(Copy-Goals,0,_,[singletons(true)]),
    Layout=layout(Out,Right,Tab,Indent,Auto,Write),
    print_one(Copy,P,Left,Layout),
    ( Goals=[] -> true
    ; write(Out,', % with constraints'),Start is Left+4,conditions(Goals,Start,Layout) ),
    ( \+ option(fullstop(true),Options,false) -> true ; put_code(Out,46) ),
    ( \+ option(nl(true),Options,false) -> true ; nl(Out) ).

margin(Out,Right) :-
    ( stream_property(Out,tty(true)),current_predicate(tty_size/2),catch(tty_size(_,Cols),_,fail)
    -> Right is max(1,Cols-8)
    ; Right=72 ).
position(Out,Default,Column) :-
    ( catch(line_position(Out,At),_,fail) -> Column=At ; Column=Default ).

conditions([G|Rest],Left,Style) :-
    Style=layout(Out,_,Tab,_,_,_),line(Out,Left,Tab),print_one(G,999,Left,Style),
    ( Rest=[] -> true ; put_code(Out,44),conditions(Rest,Left,Style) ).

print_one(Term,P,Left,layout(Out,Right,Tab,Indent,Auto,Write)) :-
    '$layout_output'(Out,Term,Write,Shown,Ready),
    layout(Shown,P,Left,layout(Out,Right,Tab,Indent,Auto,Ready)).

layout(T,P,Left,Style) :-
    Style=layout(Out,Right,_,Indent,_,Write),
    (   ( \+ compound(T) ; cyclic_term(T)
        ; T='$VAR'(_), memberchk(numbervars(true),Write)
        ; functor(T,'$portrayed',_),memberchk('$portrayed'(true),Write)
        ; memberchk(max_depth(_),Write) )
    ->  text(Out,T,P,Write)
    ;   op_shape(T,Write,Name,Q,Shape)
    ->  ( fits(T,Left,Right,Write) -> inline(T,P,Write,Out)
        ; operator(Shape,Name,Q,P,Left,Style) )
    ;   ( Indent==false ; Indent==auto, fits(T,Left,Right,Write) )
    ->  text(Out,T,P,Write)
    ;   T=[_|_], \+ memberchk(no_lists(true),Write), \+ memberchk(dotlists(true),Write)
    ->  list(T,Left,Style)
    ;   is_dict(T)
    ->  dict(T,Left,Style)
    ;   compound_name_arguments(T,Name,Args),application(Name,Args,Left,Style)
    ).

text(Out,T,P,Write) :- write_term(Out,T,[priority(P)|Write]).
fits(T,Left,Right,Write) :-
    Room is Right-Left-1,Room>=0,write_length(T,_,[max_length(Room)|Write]).

line(Out,Column,Tab) :-
    nl(Out),
    ( Tab>0 -> Tabs is Column//Tab, Spaces is Column mod Tab,
      ( Tabs>0 -> format(Out,'~*c',[Tabs,9]) ; true )
    ; Spaces=Column ),
    ( Spaces>0 -> tab(Out,Spaces) ; true ).

application(Name,Args,Left,Style) :-
    Style=layout(Out,_,Tab,Indent,Auto,Write),
    text(Out,Name,1200,Write),write(Out,'('),
    write_length(Name,N,Write),Opening is N+1,
    ( integer(Indent) -> Step=Indent
    ; Indent==auto,Auto>0,Opening>2*Auto -> Step=Auto
    ; Step=Opening ),
    Inner is Left+Step,
    ( Step<Opening -> line(Out,Inner,Tab) ; true ),
    arguments(Args,Inner,Style),write(Out,')').

arguments([],_,_).
arguments([X|Xs],Left,Style) :-
    layout(X,999,Left,Style),
    ( Xs=[] -> true
    ; Style=layout(Out,_,Tab,_,_,_),write(Out,','),line(Out,Left,Tab),
      arguments(Xs,Left,Style) ).

list([X|Xs],Left,Style) :-
    Style=layout(Out,_,Tab,_,_,_),Inner is Left+2,
    write(Out,'[ '),layout(X,999,Inner,Style),
    tail(Xs,Left,Inner,Style),line(Out,Left,Tab),write(Out,']').
tail(Rest,Left,Inner,Style) :-
    Style=layout(Out,_,Tab,_,_,_),
    ( Rest==[] -> true
    ; nonvar(Rest), Rest=[X|Xs]
    -> write(Out,','),line(Out,Inner,Tab),layout(X,999,Inner,Style),
       tail(Xs,Left,Inner,Style)
    ; line(Out,Left,Tab),write(Out,'| '),layout(Rest,999,Inner,Style) ).

dict(T,Left,Style) :-
    Style=layout(Out,_,Tab,_,Auto,Write),
    dict_pairs(T,Tag,Pairs),text(Out,Tag,1200,Write),write_length(Tag,N,Write),
    ( Pairs=[] -> write(Out,'{}')
    ; write(Out,'{ '),
      ( Auto>0,N+2>2*Auto -> Inner is Left+Auto,line(Out,Inner,Tab)
      ; Inner is Left+N+2 ),
      fields(Pairs,Inner,Style),Closing is Inner-2,line(Out,Closing,Tab),write(Out,'}') ).
fields([K-V|Pairs],Left,Style) :-
    Style=layout(Out,_,Tab,_,_,Write),
    text(Out,K,1200,Write),write(Out,': '),write_length(K,N,Write),
    Start is Left+N+2, layout(V,999,Start,Style),
    ( Pairs=[] -> true
    ; write(Out,','),line(Out,Left,Tab),fields(Pairs,Left,Style) ).

op_shape(T,Write,F,Q,Shape) :-
    compound(T), \+ T=[_|_], \+ is_dict(T), memberchk(ignore_ops(false),Write),
    compound_name_arguments(T,F,Args),option(module(M),Write,user),
    operation(Args,M:F,Q,Shape), !.

% In an operator chain, keep the separator around a symbolic token when
% the next operand would also begin with one. A parenthesis separates
% tokens without an additional space.
inline(T,P,W,Out) :-
    ( op_shape(T,W,F,Q,Shape)
    -> ( Q=<P -> inline_op(Shape,F,W,Out)
       ; write(Out,'('),inline_op(Shape,F,W,Out),write(Out,')') )
    ; text(Out,T,P,W) ).

inline_op(infix(X,L,Y,R),F,W,Out) :-
    inline(X,L,W,Out),
    ( memberchk(F,[',',';']) -> write(Out,F)
    ; separated(F,Y,R,W) -> write(Out,' '),write(Out,F),write(Out,' ')
    ; write(Out,F) ),
    inline(Y,R,W,Out).
inline_op(prefix(X,P),F,W,Out) :-
    write(Out,F),
    ( separated(F,X,P,W) -> write(Out,' ') ; true ),
    inline(X,P,W,Out).
inline_op(postfix(X,P),F,W,Out) :-
    inline(X,P,W,Out),separator(Out,F),write(Out,F).

separated(F,T,P,W) :-
    ( F==(:-) -> true
    ; sub_atom(F,0,1,_,C),char_type(C,alnum) -> true
    ; symbolic_start(T,P,W) ).
symbolic_start(T,P,W) :-
    ( op_shape(T,W,F,Q,Shape)
    -> Q=<P, ( Shape=infix(X,L,_,_) -> symbolic_start(X,L,W)
              ; Shape=postfix(X,L) -> symbolic_start(X,L,W)
              ; symbol_name(F) )
    ; T==[] -> true
    ; number(T) -> T<0
    ; functor(T,Name,_),symbol_name(Name) ).
symbol_name(F) :- atom(F),sub_atom(F,0,1,_,C),char_type(C,prolog_symbol).

operation([X,Y],F,Q,infix(X,L,Y,R)) :-
    current_op(Q,Spec,F),
    ( Spec==xfx -> L is Q-1,R=L
    ; Spec==xfy -> L is Q-1,R=Q
    ; Spec==yfx -> L=Q,R is Q-1 ).
operation([X],F,Q,Shape) :-
    current_op(Q,Spec,F),
    ( Spec==fx -> P is Q-1,Shape=prefix(X,P)
    ; Spec==fy -> Shape=prefix(X,Q)
    ; Spec==xf -> P is Q-1,Shape=postfix(X,P)
    ; Spec==yf -> Shape=postfix(X,Q) ).

operator(Shape,Name,Q,P,Left,Style) :-
    Style=layout(Out,_,Tab,_,_,_),
    ( Q>P -> write(Out,'( '),Inner is Left+2,operands(Shape,Name,Inner,true,Style),
      line(Out,Left,Tab),write(Out,')')
    ; operands(Shape,Name,Left,false,Style) ).
operands(infix(X,L,Y,R),Name,Left,Wrap,Style) :-
    Style=layout(Out,_,Tab,_,_,_),
    layout(X,L,Left,Style),
    ( memberchk(Name,[',',';',':-']) -> Tight=true ; Tight=false,write(Out,' ') ),
    write(Out,Name),
    ( Wrap==true -> line(Out,Left,Tab),Next=Left
    ; ( Tight==true -> true ; write(Out,' ') ),position(Out,Left,Next) ),
    layout(Y,R,Next,Style).
operands(prefix(X,P),Name,Left,_,Style) :-
    Style=layout(Out,_,_,_,_,Write),write(Out,Name),
    ( separated(Name,X,P,Write) -> write(Out,' ') ; true ),
    position(Out,Left,Next),layout(X,P,Next,Style).
operands(postfix(X,P),Name,Left,_,Style) :-
    Style=layout(Out,_,_,_,_,_),layout(X,P,Left,Style),separator(Out,Name),write(Out,Name).
separator(Out,Name) :-
    ( sub_atom(Name,0,1,_,C),char_type(C,alnum) -> write(Out,' ') ; true ).
